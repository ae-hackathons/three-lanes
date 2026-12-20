import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/- A fixed bipartite port graph. z is HALF the original subtour variable.
   A diagonal port is retained with z = 0, so every row has the same type. -/
namespace Ports
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def diff (a b : Bool) : ℝ := if a = b then 0 else 1
theorem diff_nn (a b : Bool) : 0 ≤ diff a b := by unfold diff; split <;> norm_num
theorem diff_self (a : Bool) : diff a a = 0 := by simp [diff]

def NontrivialCut (f : V → Bool) := ∃ i j, f i ≠ f j

def Base (z : V → V → ℝ) := ∀ f : V → Bool, NontrivialCut f →
  2 ≤ ∑ u, ∑ v, z u v * diff (f u) (f v)

structure Weights (z : V → V → ℝ) : Prop where
  sym : ∀ i j, z i j = z j i
  diag : ∀ i, z i i = 0
  nn : ∀ i j, 0 ≤ z i j
  cap : ∀ i j, z i j ≤ 1/2

structure Rotor (V : Type) where
  r : Equiv.Perm V
  orbit : ∀ f : V → Bool, (∀ i, f i = f (r i)) → ∀ i j, f i = f j

def pay (R : Rotor V) (z : V → V → ℝ) (p q : V → V → Bool) (u v : V) : ℝ :=
  diff (q u v) (p u (R.r v)) + (1-z u v)*diff (p u v) (q u v) +
  z u v * diff (p u v) (q v u)

def Lift (R : Rotor V) (z : V → V → ℝ) :=
  ∀ p q : V → V → Bool, (∃ u v i j, p u v ≠ p i j ∨ p u v ≠ q i j) →
    2 ≤ ∑ u, ∑ v, pay R z p q u v

variable {z : V → V → ℝ} (R : Rotor V) (W : Weights z) (p q : V → V → Bool)
include W

omit [Fintype V] [DecidableEq V] in
theorem pay_nn (u v : V) : 0 ≤ pay R z p q u v := by
  unfold pay
  exact add_nonneg (add_nonneg (diff_nn _ _) (mul_nonneg (by linarith [W.cap u v])
    (diff_nn _ _))) (mul_nonneg (W.nn u v) (diff_nn _ _))

def pair (F : V → V → ℝ) (u v : V) := F u v + if v = u then 0 else F v u

omit W in
theorem pair_le (F : V → V → ℝ) (nn : ∀ i j, 0 ≤ F i j) (u : V) :
    ∑ v, pair F u v ≤ ∑ i, ∑ j, F i j := by
  unfold pair
  rw [sum_add_distrib]
  have h : (∑ v, if v = u then 0 else F v u) ≤ ∑ v ∈ univ.erase u, ∑ j, F v j := by
    rw [← add_sum_erase _ _ (mem_univ u)]
    simp only [↓reduceIte, zero_add]
    apply sum_le_sum
    intro v hv
    rw [if_neg (mem_erase.mp hv).1]
    exact single_le_sum (f := F v) (fun i _ => nn v i) (mem_univ u)
  calc
    _ ≤ (∑ v, F u v) + ∑ v ∈ univ.erase u, ∑ j, F v j := add_le_add_left h _
    _ = _ := add_sum_erase _ (fun i => ∑ j, F i j) (mem_univ u)

omit W in
theorem local_charge (a b c d e : Bool) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    diff a c ≤ diff b c + (1-t)*diff a b + t*diff a e +
      ((1-t)*diff d e + t*diff d b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    norm_num [diff] <;> linarith

omit [Fintype V] in
theorem charge (u v : V) :
    diff (p u v) (p u (R.r v)) ≤ pair (pay R z p q) u v := by
  unfold pair pay
  split
  · rename_i h
    subst v
    rw [W.diag]
    generalize p u u = a
    generalize q u u = b
    generalize p u (R.r u) = c
    cases a <;> cases b <;> cases c <;> norm_num [diff]
  · rw [W.sym v u]
    linarith [local_charge (p u v) (q u v) (p u (R.r v)) (p v u) (q v u)
      (z u v) (W.nn u v) (W.cap u v), diff_nn (q v u) (p v (R.r u))]

omit W in
omit [DecidableEq V] in
theorem cycle (f : V → Bool) (h : NontrivialCut f) :
    2 ≤ ∑ i, diff (f i) (f (R.r i)) := by
  let b (i : V) : ℝ := if f i then 1 else 0
  have eq : ∑ i, (b i - b (R.r i)) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp R.r b, sub_self]
  have jump : ∃ i, f i ≠ f (R.r i) := by
    by_contra! h'
    obtain ⟨i,j,ne⟩ := h
    exact ne (R.orbit f h' i j)
  obtain ⟨i, hi⟩ := jump
  have bound (s : ℝ) (hs : s = 1 ∨ s = -1) (hs' : s * (b i - b (R.r i)) = 1) :
      2 ≤ ∑ j, diff (f j) (f (R.r j)) := by
    have nn (j : V) : 0 ≤ diff (f j) (f (R.r j)) + s * (b j - b (R.r j)) := by
      unfold b
      rcases hs with h1 | h1 <;> rw [h1] <;>
        cases hj : f j <;> cases hk : f (R.r j) <;> norm_num [diff]
    have v := single_le_sum (s := univ) (fun j _ => nn j) (mem_univ i)
    rw [sum_add_distrib, ← mul_sum, eq, hs', show diff (f i) (f (R.r i)) = 1 from
      if_neg hi] at v
    linarith
  cases h1 : f i <;> cases h2 : f (R.r i) <;> simp [h1,h2] at hi
  · exact bound (-1) (Or.inr rfl) (by norm_num [b,h1,h2])
  · exact bound 1 (Or.inl rfl) (by norm_num [b,h1,h2])

omit W in
theorem double_charge (a b d e : Bool) (t : ℝ) (_ht : 0 ≤ t) (hu : t ≤ 1/2)
    (ne : a ≠ b) :
    2 ≤ diff b a + (1-t)*diff a b + t*diff a e +
      ((1-t)*diff d e + t*diff d b) := by
  cases a <;> cases b <;> cases d <;> cases e <;>
    simp [diff] at * <;> linarith

omit [Fintype V] in
theorem spike (u v : V) (hc : p u (R.r v) = p u v) (hne : p u v ≠ q u v) :
    2 ≤ pair (pay R z p q) u v := by
  unfold pair pay
  rw [hc]
  split
  · rename_i h
    subst v
    rw [W.diag]
    norm_num [diff,hne,Ne.symm hne]
  · rw [W.sym v u]
    linarith [double_charge (p u v) (q u v) (p v u) (q v u) (z u v)
      (W.nn u v) (W.cap u v) hne, diff_nn (q v u) (p v (R.r u))]

theorem cut_iff : Lift R z ↔ Base z := by
  constructor
  · intro l f h
    obtain ⟨i,j,hij⟩ := h
    have t := l (fun i _ => f i) (fun i _ => f i) ⟨i,i,j,j,Or.inl hij⟩
    simpa [pay,diff_self] using t
  intro base a b h
  have nn := pay_nn R W a b
  by_cases mix : ∃ i, NontrivialCut (a i)
  · obtain ⟨i,hi⟩ := mix
    exact (cycle R _ hi).trans ((sum_le_sum (fun j _ => charge R W a b i j)).trans
      (pair_le _ nn i))
  have const (i j k : V) : a i j = a i k :=
    by_contra fun ne => mix ⟨i,j,k,ne⟩
  by_cases off : ∃ i j, a i j ≠ b i j
  · obtain ⟨i,j,hj⟩ := off
    have hnn (k : V) : 0 ≤ pair (pay R z a b) i k := by
      unfold pair
      split
      · simpa using nn i k
      · exact add_nonneg (nn i k) (nn k i)
    exact (spike R W a b i j (const i _ _) hj).trans
      ((single_le_sum (s := univ) (fun k _ => hnn k) (mem_univ j)).trans (pair_le _ nn i))
  push_neg at off
  have e : b = a := (funext fun i => funext (off i)).symm
  subst b
  let f (i : V) := a i i
  have fa (i j : V) : a i j = f i := const i j i
  obtain ⟨i,j,k,l,ne⟩ := h
  have hf : NontrivialCut f := ⟨i,k,by simpa [fa i j,fa k l] using ne⟩
  have eq : a = fun i _ => f i := funext fun i => funext (fa i)
  rw [eq]
  simpa [pay,diff_self] using base f hf

omit [Fintype V] [DecidableEq V] in
theorem degrees (i j : V) : 1 + (1-z i j) + z i j = 2 ∧
    1 + (1-z i j) + z j i = 2 := by rw [W.sym j i]; constructor <;> ring

omit W [DecidableEq V] in
theorem cost (d : V → V → ℝ) (h : ∀ i, d i i = 0) :
    (∑ i, ∑ j, (d i i + (1-z i j)*d i i + z i j*d i j)) =
    ∑ i, ∑ j, z i j*d i j := by simp [h]

end
end Ports
#print axioms Ports.cut_iff
#print axioms Ports.degrees
#print axioms Ports.cost

namespace Ports
noncomputable section
variable {V : Type}

def travel (d : V → V → ℝ) (finish : V) : V → List V → ℝ
  | i, [] => d i finish
  | i, j :: js => d i j + travel d finish j js

/-- We allow repetitions and require every city to occur in the list.
The start can be repeated at zero cost. -/
def Affordable (d : V → V → ℝ) (B : ℝ) : Prop :=
  ∃ s l, (∀ i, i ∈ l) ∧ travel d s s l ≤ B

abbrev Port (V : Type) := V × V × Bool
def pull (d : V → V → ℝ) (a b : Port V) := d a.1 b.1

theorem travel_map (d : V → V → ℝ) (s a : Port V) (l : List (Port V)) :
    travel d s.1 a.1 (l.map Prod.fst) = travel (pull d) s a l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons,travel,ih b]; rfl

theorem project (d : V → V → ℝ) (B : ℝ) (h : Affordable (pull d) B) :
    Affordable d B := by
  obtain ⟨s,l,hv,hc⟩ := h
  refine ⟨s.1,l.map Prod.fst,fun i => ?_, by rwa [travel_map]⟩
  exact List.mem_map.mpr ⟨(i,i,true), hv _,rfl⟩

variable [Fintype V]
def block (i : V) : List (Port V) :=
  (Finset.univ : Finset (V × Bool)).toList.map (fun a => (i,a))

theorem inBlock (a : Port V) : a ∈ block a.1 := by
  exact List.mem_map.mpr ⟨a.2, by simp, rfl⟩

omit [Fintype V] in
theorem flat (d : V → V → ℝ) (diag : ∀ i, d i i = 0)
    (s : Port V) (i : V) (l : List (V × Bool)) (t : List (Port V)) (a : Port V)
    (ha : a.1 = i) :
    travel (pull d) s a (l.map (fun b => (i,b)) ++ t) =
      travel (pull d) s a t := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons,List.cons_append,travel,ih (i,b) rfl]
    rw [show pull d a (i,b) = 0 by simp [pull,ha,diag],zero_add]
    cases t <;> simp [travel,pull,ha]

def expand (l : List V) : List (Port V) := l.flatMap (fun i => (i,i,false) :: block i)

theorem travel_expand (d : V → V → ℝ) (diag : ∀ i, d i i = 0)
    (s a : Port V) (l : List V) :
    travel (pull d) s a (expand l) = travel d s.1 a.1 l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [show expand (b :: l) = (b,b,false) :: (block b ++ expand l) by rfl, travel,
        block, flat d diag s b _ _ _ rfl, ih, travel]
    rfl

theorem tour_iff (d : V → V → ℝ) (diag : ∀ i, d i i = 0) (B : ℝ) :
    Affordable (pull d) B ↔ Affordable d B := by
  refine ⟨project d B, ?_⟩
  rintro ⟨s,l,hv,hc⟩
  refine ⟨(s,s,false),expand l,fun a => ?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨a.1,hv _,List.mem_cons_of_mem _ (inBlock a)⟩
  · rw [travel_expand d diag]; exact hc

def baseCost (z d : V → V → ℝ) := ∑ i, ∑ j, z i j*d i j
def liftedCost (R : Rotor V) (z : V → V → ℝ) (d : Port V → Port V → ℝ) :=
  ∑ i, ∑ j, (d (i,j,true) (i,R.r j,false) +
    (1-z i j)*d (i,j,false) (i,j,true) + z i j*d (i,j,false) (j,i,true))

theorem lift_cost (R : Rotor V) (z d : V → V → ℝ) (diag : ∀ i, d i i = 0) :
    liftedCost R z (pull d) = baseCost z d := cost d diag

/-- Equivalence of the violation predicates. The base degree condition is
sum z = 1. No optimality of the candidate vector is required. -/
theorem violation_iff [DecidableEq V] (R : Rotor V) (z d : V → V → ℝ)
    (W : Weights z) (diag : ∀ i, d i i = 0) (α : ℝ) :
    (Base z ∧ (∀ i, ∑ j, z i j = 1) ∧ ¬ Affordable d (α * baseCost z d)) ↔
    (Lift R z ∧ (∀ i, ∑ j, z i j = 1) ∧
      ¬ Affordable (pull d) (α * liftedCost R z (pull d))) := by
  rw [cut_iff R W, lift_cost R z d diag, tour_iff d diag]

end
end Ports
#print axioms Ports.tour_iff
#print axioms Ports.violation_iff
