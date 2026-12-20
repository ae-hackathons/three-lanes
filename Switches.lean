import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- A partition theorem for arbitrary finite contact multigraphs.
   Vertices V are initial circuits, E are switches. No graph library. -/
namespace Switches
open Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
variable (l r : E → V)

def colors (c : V → V) := univ.image c
def live (c : V → V) := univ.filter fun e => c (l e) ≠ c (r e)
def merge (c : V → V) (e : E) (v : V) :=
  if c v = c (l e) then c (r e) else c v

inductive Trace : (V → V) → List E → Prop where
  | done (c) (h : (colors c).card ≤ 1) : Trace c []
  | step (c e t) (h : c (l e) ≠ c (r e)) (rest : Trace (merge l r c e) t) :
      Trace c (e :: t)

def Expand (w : E → ℝ) : Prop :=
  ∀ c : V → V, (colors c).card - (1 : ℝ) ≤ ∑ e ∈ live l r c, w e

omit [Fintype E] in
theorem drop (c : V → V) (e : E) (ne : c (l e) ≠ c (r e)) :
    (colors (merge l r c e)).card + 1 = (colors c).card := by
  have eq : colors (merge l r c e) = (colors c).erase (c (l e)) := by
    ext x
    simp only [colors,mem_image,mem_univ,true_and,mem_erase]
    constructor
    · rintro ⟨i,rfl⟩
      unfold merge
      split
      · exact ⟨ne.symm,r e,rfl⟩
      · rename_i h; exact ⟨h,i,rfl⟩
    · rintro ⟨h,i,rfl⟩
      exact ⟨i,if_neg h⟩
  rw [eq,card_erase_add_one]
  exact mem_image_of_mem c (mem_univ _)

omit [Fintype V] in
theorem shrink (c : V → V) (e : E) :
    live l r (merge l r c e) ⊆ live l r c := by
  intro j hj
  simp only [live,mem_filter,mem_univ,true_and] at *
  intro h
  exact hj (by unfold merge; rw [h])

/-- Subtract the least price from every live switch. A zero-price merge
then lowers the number of colors. The proof charges the price level once. -/
theorem grow (w : E → ℝ) (nw : ∀ e, 0 ≤ w e) (ex : Expand l r w)
    (n : ℕ) (c : V → V) (size : (colors c).card = n)
    (d : E → ℝ) (nd : ∀ j ∈ live l r c, 0 ≤ d j) :
    ∃ t, Trace l r c t ∧ (t.map d).sum ≤ ∑ j ∈ live l r c, w j * d j ∧
      t.length + 1 = max 1 n ∧ ∀ j ∈ t, j ∈ live l r c := by
  induction n generalizing c d with
  | zero =>
    refine ⟨[],.done c (by omega),?_,rfl,by simp⟩
    exact sum_nonneg fun j h => mul_nonneg (nw j) (nd j h)
  | succ n ih =>
    by_cases small : n = 0
    · subst n
      refine ⟨[],.done c (by omega),?_,rfl,by simp⟩
      exact sum_nonneg fun j h => mul_nonneg (nw j) (nd j h)
    have bound := ex c
    rw [size,Nat.cast_succ,add_sub_cancel_right] at bound
    have nonempty : (live l r c).Nonempty := by
      by_contra emp
      rw [not_nonempty_iff_eq_empty.mp emp,sum_empty] at bound
      have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero small
      linarith
    obtain ⟨e,he,least⟩ := exists_min_image _ d nonempty
    have ne := (mem_filter.mp he).2
    have sub := shrink l r c e
    have len := drop l r c e ne
    obtain ⟨t,tr,cost,ht,used⟩ := ih (merge l r c e) (by omega) (fun j => d j - d e)
      (fun j h => sub_nonneg.mpr (least j (sub h)))
    refine ⟨e::t,.step c e t ne tr,?_,by simp only [List.length_cons]; omega,?_⟩
    · have up := sum_le_sum_of_subset_of_nonneg sub
        (f := fun j => w j * (d j - d e))
        (fun j hj _ => mul_nonneg (nw j) (sub_nonneg.mpr (least j hj)))
      have a := cost.trans up
      simp only [mul_sub,sum_sub_distrib,← sum_mul] at a
      have shift : (t.map (fun j => d j - d e)).sum =
          (t.map d).sum - t.length * d e := by
        clear cost a ht used tr
        induction t with
        | nil => simp
        | cons b t ih' => simp only [List.map_cons,List.sum_cons,List.length_cons,
            Nat.cast_succ,ih']; ring
      rw [shift] at a
      have ht' : (t.length : ℝ) + 1 = n := by exact_mod_cast (show t.length + 1 = n by omega)
      have p := mul_le_mul_of_nonneg_right bound (nd e he)
      rw [← ht'] at p
      simp only [List.map_cons,List.sum_cons]
      linarith
    · intro j hj
      rcases List.mem_cons.mp hj with h | h
      · exact h.symm ▸ he
      · exact sub (used j h)

def Toll (c : V → V) (e : E) : ℝ := if c (l e) = c (r e) then 0 else 1

omit [Fintype E] in
theorem lower {c : V → V} {t : List E} (tr : Trace l r c t)
    (f : V → V) (coarse : ∀ i j, c i = c j → f i = f j)
    (d : E → ℝ) (hd : ∀ e, Toll l r f e ≤ d e) :
    (colors f).card - (1:ℝ) ≤ (t.map d).sum := by
  induction tr generalizing f with
  | done c h =>
    have h1 : (colors f).card ≤ 1 := by
      apply card_le_one.mpr
      simp only [colors,mem_image,mem_univ,true_and]
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact coarse i j (card_le_one.mp h _ (mem_image_of_mem c (mem_univ i))
        _ (mem_image_of_mem c (mem_univ j)))
    simp only [List.map_nil,List.sum_nil,sub_nonpos]
    exact_mod_cast h1
  | step c e t ne rest ih =>
    have co : ∀ i j, merge l r c e i = merge l r c e j →
        merge l r f e i = merge l r f e j := by
      intro i j h
      unfold merge at *
      split at h <;> split at h <;> rename_i a b
      · rw [coarse _ _ a,coarse _ _ b]
      · rw [coarse _ _ a,← coarse _ _ h]; simp
      · rw [coarse _ _ h,coarse _ _ b]; simp
      · rw [coarse _ _ h]
    have price (j : E) : Toll l r (merge l r f e) j ≤ d j := by
      apply le_trans _ (hd j)
      unfold Toll merge
      by_cases eq : f (l j) = f (r j)
      · simp [eq]
      · rw [if_neg eq]; split_ifs <;> norm_num
    have a := ih _ co price
    have b := hd e
    unfold Toll at b
    simp only [List.map_cons,List.sum_cons]
    split at b
    · rename_i h
      have eq : merge l r f e = f := by
        funext i
        unfold merge
        split <;> simp_all only [← h]
      rw [eq] at a
      linarith
    · rename_i h
      have sz : ((colors (merge l r f e)).card : ℝ) + 1 = (colors f).card := by
        exact_mod_cast drop l r f e h
      linarith

theorem criterion (w : E → ℝ) (nn : ∀ e, 0 ≤ w e) :
    Expand l r w ↔ ∀ d : E → ℝ, (∀ e, 0 ≤ d e) →
    ∃ t, Trace l r id t ∧ (t.map d).sum ≤ ∑ j, w j * d j := by
  constructor
  · intro h d hd
    obtain ⟨t,tr,b,_⟩ := grow l r w nn h _ id rfl d (fun e _ => hd e)
    exact ⟨t,tr,b.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun j _ _ => mul_nonneg (nn j) (hd j))⟩
  · intro h c
    obtain ⟨t,tr,bd⟩ := h (Toll l r c) (by intro e; unfold Toll; split <;> norm_num)
    have a := lower l r tr c (fun _ _ h => congrArg c h) _ (fun j => le_rfl)
    apply le_trans (a.trans bd)
    simp [Toll,live,sum_filter,ite_not]

theorem four_thirds (x gap : E → ℝ) (base : ℝ) (hb : 0 ≤ base)
    (nx : ∀ e, 0 ≤ x e) (ng : ∀ e, 0 ≤ gap e)
    (ex : Expand l r (fun e => 4/3 * x e)) :
    ∃ t, Trace l r id t ∧ base + (t.map gap).sum ≤
      4/3 * (base + ∑ e, x e * gap e) := by
  obtain ⟨t,h,b⟩ := (criterion l r _ (fun e => mul_nonneg (by norm_num) (nx e))).mp ex gap ng
  refine ⟨t,h,?_⟩
  simp only [mul_assoc,← mul_sum] at b
  linarith

end
end Switches
#print axioms Switches.criterion
#print axioms Switches.four_thirds
