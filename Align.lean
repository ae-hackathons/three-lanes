import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Push

namespace Align
open Finset
variable {V E Ω : Type} (l r : E → V)

def Cross (c : V → Bool) (e : E) := c (l e) ≠ c (r e)
def PairCut (e f : E) : Prop :=
  e ≠ f ∧ ∃ c, ∀ j, Cross l r c j ↔ j = e ∨ j = f

theorem symm {e f : E} (h : PairCut l r e f) : PairCut l r f e := by
  obtain ⟨ne,c,hc⟩ := h
  exact ⟨ne.symm,c,fun j => (hc j).trans or_comm⟩

def Independent (s : Finset E) : Prop :=
  ∀ e ∈ s, ∀ f ∈ s, ¬ PairCut l r e f

theorem reserves [Fintype E] :
    ∃ s : Finset E, Independent l r s ∧ ∀ e ∉ s, ∃ f ∈ s, PairCut l r e f := by
  classical
  let t := univ.filter (Independent l r)
  have h : t.Nonempty := ⟨∅,by simp [t,Independent]⟩
  obtain ⟨s,hs,maxi⟩ := t.exists_maximal h
  have is := (mem_filter.mp hs).2
  refine ⟨s,is,?_⟩
  intro e he
  by_contra! bad
  apply maxi (insert e s) _ (ssubset_insert he)
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i hi j hj a
  rcases mem_insert.mp hi with rfl|hi2 <;> rcases mem_insert.mp hj with rfl|hj2
  · exact a.1 rfl
  · exact bad _ hj2 a
  · exact bad _ hi2 (symm l r a)
  · exact is _ hi2 _ hj2 a

def Heads (s : Finset E) (owner : E → V) (root : V) : Prop :=
  (∀ e ∈ s, (owner e = l e ∨ owner e = r e) ∧ owner e ≠ root) ∧
  ∀ e ∈ s, ∀ f ∈ s, owner e = owner f → e = f

theorem assign (minimal : ∀ e, ∃ f, PairCut l r e f) (s : Finset E)
    (ind : Independent l r s) (root : V) : ∃ owner, Heads l r s owner root := by
  classical
  induction s using Finset.strongInductionOn generalizing root with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|⟨e,he⟩
    · subst s; exact ⟨l,by simp [Heads]⟩
    obtain ⟨f,hf⟩ := minimal e
    have out : f ∉ s := fun h => ind e he f h hf
    obtain ⟨_,c,hc⟩ := hf
    have ne : c (l e) ≠ c (r e) := (hc e).mpr (Or.inl rfl)
    obtain ⟨v,hv,diff⟩ : ∃ v, (v = l e ∨ v = r e) ∧ c v ≠ c root := by
      by_cases hl : c (l e) = c root
      · exact ⟨r e,Or.inr rfl,by rw [←hl];exact ne.symm⟩
      · exact ⟨l e,Or.inl rfl,hl⟩
    let S (b : Bool) := s.filter fun j => j ≠ e ∧ c (l j) = b
    have sub (b) : S b ⊂ s := (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨e,he,by simp [S]⟩
    let avoid (b : Bool) := if b = c root then root else v
    have get (b) := ih (S b) (sub b)
      (fun i hi j hj => ind i ((sub b).1 hi) j ((sub b).1 hj)) (avoid b)
    choose a ha using get
    let o (j : E) := if j = e then v else a (c (l j)) j
    have aux (j) (hj : j ∈ s) (dj : j ≠ e) :
        (o j = l j ∨ o j = r j) ∧ c (o j) = c (l j) ∧ o j ≠ root ∧ o j ≠ v := by
      have h := (ha (c (l j))).1 j (mem_filter.mpr ⟨hj,dj,rfl⟩)
      have eq : c (l j) = c (r j) := by
        by_contra no
        exact out (((hc j).mp no).resolve_left dj ▸ hj)
      have p : o j = l j ∨ o j = r j := by simpa [o,dj] using h.1
      have q : c (o j) = c (l j) := by rcases p with t|t <;> simp [t,eq]
      have w : o j ≠ avoid (c (l j)) := by simpa [o,dj] using h.2
      unfold avoid at w
      split at w
      · rename_i h'
        exact ⟨p,q,w,fun h => diff (by rw [←h,q,h'])⟩
      · rename_i h'
        exact ⟨p,q,fun h => h' (by rw [←q,h]),w⟩
    refine ⟨o,?_,?_⟩
    · intro j hj
      by_cases t : j = e
      · subst j; simp only [o,if_pos rfl]; exact ⟨hv,fun h => diff (congrArg c h)⟩
      · exact ⟨(aux j hj t).1,(aux j hj t).2.2.1⟩
    intro i hi j hj h
    have oe : o e = v := if_pos rfl
    by_cases di : i = e
    · subst i
      by_contra d
      exact (aux j hj (Ne.symm d)).2.2.2 (h.symm.trans oe)
    by_cases dj : j = e
    · subst j
      exact False.elim ((aux i hi di).2.2.2 (h.trans oe))
    have b : c (l i) = c (l j) := by rw [←(aux i hi di).2.1,h,(aux j hj dj).2.1]
    apply (ha (c (l j))).2 i (mem_filter.mpr ⟨hi,di,b⟩) j (mem_filter.mpr ⟨hj,dj,rfl⟩)
    simpa only [o,if_neg di,if_neg dj,b] using h


abbrev Flag := Option Bool
variable [Fintype Ω]

def Balanced (f : Ω → Flag) := ∀ a, 3 * Fintype.card {i // f i = a} = Fintype.card Ω

theorem reorder (f g : Ω → Flag) (hf : Balanced f) (hg : Balanced g) :
    ∃ p : Equiv.Perm Ω, ∀ i, g (p i) = f i := by
  let b (a : Flag) : {i // f i = a} ≃ {i // g i = a} :=
    Fintype.equivOfCardEq (by have u := hf a; have v := hg a; omega)
  let p := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight b).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨p,fun i => (b (f i) ⟨i,rfl⟩).property⟩

theorem perm_balanced (f : Ω → Flag) (h : Balanced f) (p : Equiv.Perm Ω) :
    Balanced (fun i => f (p i)) := by
  intro a
  let e : {i // f (p i) = a} ≃ {i // f i = a} :=
    { toFun := fun i => ⟨p i,i.property⟩
      invFun := fun i => ⟨p.symm i,by simp [i.property]⟩
      left_inv := by intro i; ext; simp
      right_inv := by intro i; ext; simp }
  rw [Fintype.card_congr e]
  exact h a

variable [Fintype E]
def bit (x : Flag) : ℕ := if x = none then 0 else 1
def incid (a : V → E → Flag) (c : V → Bool) (j : E) : ℕ :=
  (if c (l j) then bit (a (l j) j) else 0) +
  (if c (r j) then bit (a (r j) j) else 0)

def LocalEven (a : V → E → Ω → Flag) :=
  ∀ (w : V → Ω) (c : V → Bool),
    ∃ k : ℕ, (∑ j, incid l r (fun v e => a v e (w v)) c j) = 2*k

theorem synchronized (a : V → E → Flag)
    (even : ∀ c, ∃ k : ℕ, (∑ j, incid l r a c j) = 2*k)
    (ok : ∀ j, bit (a (l j) j) = bit (a (r j) j))
    (e f : E) (pair : PairCut l r e f) :
    bit (a (l e) e) = bit (a (l f) f) := by
  classical
  obtain ⟨ne,c,hc⟩ := pair
  have one (j) (h : Cross l r c j) : incid l r a c j = bit (a (l j) j) := by
    unfold incid
    rw [←ok j]
    unfold Cross at h
    cases h1 : c (l j) <;> cases h2 : c (r j) <;> simp_all only [Bool.false_eq_true,
      Bool.true_eq_false,ne_eq,not_true_eq_false,↓reduceIte,zero_add,add_zero]
  obtain ⟨k,hk⟩ := even c
  rw [← add_sum_erase _ _ (mem_univ e),
    ← add_sum_erase _ _ (show f ∈ univ.erase e by simp [ne.symm]),
    one e ((hc e).mpr (Or.inl rfl)),one f ((hc f).mpr (Or.inr rfl))] at hk
  let rest := (univ.erase e).erase f
  have hrest : ∑ j ∈ rest, incid l r a c j =
      2 * ∑ j ∈ rest, if c (l j) then bit (a (l j) j) else 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have eq : c (l j) = c (r j) := by
      by_contra h
      exact ((hc j).mp h).elim (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1
    unfold incid
    rw [eq,ok j,two_mul]
  rw [hrest] at hk
  unfold bit at hk ⊢
  split_ifs at hk ⊢ <;> omega

def Valid (a : V → E → Ω → Flag) (p : V → Equiv.Perm Ω) :=
  ∀ e i, bit (a (l e) e (p (l e) i)) = bit (a (r e) e (p (r e) i))

theorem couple (s : Finset E) (mate : ∀ e ∉ s, ∃ f ∈ s, PairCut l r e f)
    (a : V → E → Ω → Flag)
    (bal : ∀ v e, v = l e ∨ v = r e → Balanced (a v e))
    (start : Valid l r a (fun _ => Equiv.refl _)) (even : LocalEven l r a)
    (t : Finset E) (good : ∀ e ∈ t, e ∉ s) :
    ∃ p : V → Equiv.Perm Ω, Valid l r a p ∧ ∀ e ∈ t, ∀ i,
      a (l e) e (p (l e) i) = a (r e) e (p (r e) i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => Equiv.refl _,start,by simp⟩
  | @insert e t et ih =>
    obtain ⟨p,valid,agree⟩ := ih (fun j hj => good j (mem_insert_of_mem hj))
    obtain ⟨f,hf,ef,c,hc⟩ := mate e (good e (mem_insert_self _ _))
    have ne : c (l e) ≠ c (r e) := (hc e).mpr (Or.inl rfl)
    obtain ⟨q,hq⟩ := reorder _ _
      (perm_balanced _ (bal (l e) e (Or.inl rfl)) (p (l e)))
      (perm_balanced _ (bal (r e) e (Or.inr rfl)) (p (r e)))
    refine ⟨fun v => if c v = c (l e) then p v else q.trans (p v),?_,?_⟩
    · intro j i
      by_cases h : c (l j) = c (r j)
      · simp only [h]; split
        · exact valid j i
        · exact valid j (q i)
      rcases (hc j).mp h with eq|eq
      · subst j; simp only [↓reduceIte,if_neg ne.symm,Equiv.trans_apply,hq]
      subst j
      have sync (w : Ω) := synchronized l r (fun v j => a v j (p v w))
        (even (fun v => p v w)) (fun j => valid j w) e f ⟨ef,c,hc⟩
      have keep : bit (a (l f) f (p (l f) (q i))) = bit (a (l f) f (p (l f) i)) :=
        (sync (q i)).symm.trans ((valid e (q i)).trans ((congrArg bit (hq i)).trans (sync i)))
      simp only [Equiv.trans_apply]
      split_ifs <;> simp only [Equiv.trans_apply,← valid f,keep]
    · intro j hj i
      rcases mem_insert.mp hj with rfl|ht
      · simp only [↓reduceIte,if_neg ne.symm]; exact (hq i).symm
      have h : c (l j) = c (r j) := by
        by_contra h
        rcases (hc j).mp h with rfl|rfl
        · contradiction
        · exact good _ (mem_insert_of_mem ht) hf
      simp only [h]
      split
      · exact agree j ht i
      · exact agree j ht (q i)
end Align
#print axioms Align.couple
#print axioms Align.assign
#print axioms Align.reserves

namespace Align
open Finset
noncomputable section
variable {Ω : Type} [Fintype Ω]

def fee (A b c : ℝ) : Flag → ℝ
  | none => b+c
  | some false => A+b
  | some true => A+c

theorem uniform (f : Ω → Flag) (h : Balanced f) (v : Flag → ℝ) :
    3 * ∑ i, v (f i) = Fintype.card Ω * (v none + v (some false) + v (some true)) := by
  have t (a : Flag) : 3 * (∑ i, if f i = a then v a else 0) = Fintype.card Ω * v a := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
    have z := h a
    rw [Fintype.card_subtype] at z
    rw [show 3 * ((univ.filter fun i => f i = a).card : ℝ) = Fintype.card Ω by
      exact_mod_cast z]
  have pt (i) : v (f i) = (if f i = none then v none else 0) +
      (if f i = some false then v (some false) else 0) +
      (if f i = some true then v (some true) else 0) := by
    cases f i with
    | none => simp
    | some x => cases x <;> simp
  simp only [pt,sum_add_distrib,mul_add,t]

theorem square_fee (f : Ω → Flag) (h : Balanced f) (A b c : ℝ) :
    3 * ∑ i, fee A b c (f i) = Fintype.card Ω * (2*(A+b+c)) := by
  rw [uniform f h]; simp only [fee]; ring

theorem gap_fee (f : Ω → Flag) (h : Balanced f) (a : Flag) (d : ℝ) :
    3 * (∑ i, (d + if f i = a then d else 0)) = Fintype.card Ω * (4*d) := by
  have z := h a
  rw [Fintype.card_subtype] at z
  have zz : 3 * ((univ.filter fun i => f i = a).card : ℝ) = Fintype.card Ω := by
    exact_mod_cast z
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  linarith [congrArg (fun t : ℝ => t*d) zz]

theorem aggregate {E : Type} [Fintype E] [Nonempty Ω]
    (cost : Ω → ℝ) (bound : E → ℝ) (charge : E → Ω → ℝ)
    (covered : ∀ i, cost i ≤ ∑ e, charge e i)
    (valid : ∀ e, 3 * ∑ i, charge e i ≤ Fintype.card Ω * (4*bound e)) :
    ∃ i, 3 * cost i ≤ 4 * ∑ e, bound e := by
  by_contra! h
  have u := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
    (fun i _ => (h i).trans_le (mul_le_mul_of_nonneg_left (covered i) (by norm_num)))
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_sum,sum_comm] at u
  have v := sum_le_sum (s := univ) (fun e _ => valid e)
  rw [← mul_sum,← mul_sum,← mul_sum] at v
  exact (not_lt_of_ge v) u

theorem active_degree (preferred chosen : Bool) :
    let keep : ℕ := if preferred = chosen then 1 else 0
    (∀ port : Bool, (1 + (if port = preferred then 1 else 0) + keep +
       (if port = chosen then 1 else 0)) % 2 = 0) := by
  intro keep port
  unfold keep
  cases preferred <;> cases chosen <;> cases port <;> decide

end
end Align
#print axioms Align.square_fee
#print axioms Align.gap_fee
#print axioms Align.aggregate
#print axioms Align.active_degree

namespace Align
variable {V : Type}
def Closed (g : List (V × V)) (c : V → Bool) :=
  ∀ e ∈ g, c e.1 = c e.2

def crosses (g : List (V × V)) (c : V → Bool) : ℕ :=
  (g.filter fun e => c e.1 != c e.2).length

theorem closed_zero {g : List (V × V)} {c : V → Bool}
    (h : Closed g c) : crosses g c = 0 := by
  unfold crosses
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he; simp [h e he]

/-- Splicing separate even components creates no new zero cuts.
The old separating cut is destroyed. -/
theorem splice (g : List (V × V)) (a b c d : V) (sep : V → Bool)
    (gs : Closed g sep) (ab : sep a = true) (bb : sep b = true)
    (cc : sep c = false) (dd : sep d = false)
    (even : ∀ f, crosses ((a,b)::(c,d)::g) f % 2 = 0) :
    (∀ f, Closed ((a,c)::(b,d)::g) f → Closed ((a,b)::(c,d)::g) f) ∧
    ¬ Closed ((a,c)::(b,d)::g) sep := by
  refine ⟨?_,fun h => ?_⟩
  · intro f new
    have ac : f a = f c := new (a,c) (by simp)
    have bd : f b = f d := new (b,d) (by simp)
    have gf : Closed g f := fun e h => new e (by simp [h])
    let t : V → Bool := fun v => sep v && f v
    have gt : Closed g t := by
      intro e he; unfold t; rw [gs e he,gf e he]
    have zero := closed_zero gt
    have z := even t
    have eq : f a = f b := by
      by_contra h
      have h1 : (t a != t b) = true := by simp [t,ab,bb,h]
      have h2 : (t c != t d) = false := by simp [t,cc,dd]
      unfold crosses at z zero
      simp [List.filter_cons,h1,h2,zero] at z
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl|rfl|he
    · exact eq
    · exact ac.symm.trans (eq.trans bd)
    · exact gf e he
  · have ac : sep a = sep c := h (a,c) (by simp)
    simp [ab,cc] at ac
end Align
#print axioms Align.splice
