import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Arithmetic and finite sum certificates for Three Lanes.
The paper constructs the walks whose costs supply the hypotheses. -/
namespace Lanes
open Finset

structure Row (m : ℕ) where
  pos : 0 < m
  w : Fin m → ℝ
  a : ℝ
  b : ℝ
  left : 1 ≤ (∑ i, w i) + a - b
  right : 1 ≤ (∑ i, w i) + b - a
  split : ∀ i, 1 ≤ (∑ j, w j) + a + b - 2 * w i

namespace Row
variable {m : ℕ} (r : Row m)
def s := ∑ i, r.w i
noncomputable def h (m : ℕ) : ℝ := 1 / (m : ℝ)
noncomputable def δ := r.s + r.a + r.b - 1 - 2 * h m

theorem chain : 1 ≤ r.s := by
  unfold s
  linarith [r.left, r.right]

theorem edge (i : Fin m) : r.w i ≤ h m + r.δ / 2 := by
  unfold δ s
  linarith [r.split i]

theorem total : r.s ≤ 1 + m * r.δ / 2 := by
  have p : 0 < (m : ℝ) := by exact_mod_cast r.pos
  have t := sum_le_sum (s := univ) (fun i _ => r.edge i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add,
    h, mul_one_div_cancel (ne_of_gt p)] at t
  unfold s
  linarith

theorem slack : 0 ≤ r.δ := by
  have p : 0 < (m : ℝ) := by exact_mod_cast r.pos
  by_contra! q
  linarith [r.total, r.chain, mul_neg_of_pos_of_neg p q]

theorem arms : |r.a - h m| + |r.b - h m| ≤ (m + 1 : ℝ) * r.δ := by
  have u := r.total
  have v := r.chain
  unfold s at u v
  have z := r.slack
  have D : r.δ = (∑ i, r.w i) + r.a + r.b - 1 - 2*h m := rfl
  rw [abs_eq_max_neg, abs_eq_max_neg]
  have q := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) z
  simp only [max_def]
  split <;> split <;> linarith [r.left,r.right]

theorem variation : ∑ i, |r.w i - h m| ≤ m * r.δ := by
  have p : 0 < (m : ℝ) := by exact_mod_cast r.pos
  have t := sum_le_sum (s := univ) (fun i _ =>
    show |r.w i - h m| ≤ r.δ + h m - r.w i from
      abs_le.mpr ⟨by linarith [r.slack], by linarith [r.edge i]⟩)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_add, h, mul_one_div_cancel (ne_of_gt p)] at t
  have v := r.chain
  unfold s at v
  unfold h
  linarith

theorem rigid (eq : r.δ = 0) :
    r.a = h m ∧ r.b = h m ∧ ∀ i, r.w i = h m := by
  have u := r.arms
  have v := r.variation
  rw [eq,mul_zero] at u v
  refine ⟨sub_eq_zero.mp (abs_nonpos_iff.mp ?_), sub_eq_zero.mp (abs_nonpos_iff.mp ?_), ?_⟩
  · linarith [abs_nonneg (r.b - h m)]
  · linarith [abs_nonneg (r.a - h m)]
  · intro i
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans
      (single_le_sum (f := fun j => |r.w j - h m|) (fun j _ => abs_nonneg _) (mem_univ i)) v))
end Row
end Lanes

namespace Lanes
open Finset

/-- Contributions between B(y) and A(x), in the order of the cross walk.
The first detour is replaced at x=0, the second at y=1. -/
noncomputable def prefixCost (x a b c : ℝ) := if x = 0 then b+c else b+a+2*(x-a)+a+c
noncomputable def suffixCost (y a b c : ℝ) := if y = 1 then c+a else c+b+2*(1-y-b)+b+a

theorem cross (x y a b c d ε : ℝ)
    (walk : 4 + 2*(a+b+c) ≤ d + y + prefixCost x a b c + 1 +
      suffixCost y a b c + (1-x) + ε) :
    a+b+y-x-ε ≤ d := by
  unfold prefixCost suffixCost at walk
  split at walk <;> split at walk <;> linarith

/-- Any ratio based on three rows reaches the bound only at zero slack. -/
theorem exact {i j k : ℕ} (A : Row i) (B : Row j) (C : Row k)
    (eq : A.s+A.a+A.b + (B.s+B.a+B.b) + (C.s+C.a+C.b) =
      3+2*(Row.h i + Row.h j + Row.h k)) :
    A.δ = 0 ∧ B.δ = 0 ∧ C.δ = 0 := by
  have t : A.δ + B.δ + C.δ = 0 := by unfold Row.δ; linarith
  constructor
  · linarith [A.slack,B.slack,C.slack]
  constructor <;> linarith [A.slack,B.slack,C.slack]

/-- Sum the cut bound on a common subdivision. H counts horizontal
crossings, U counts uncovered rows, w gives interval lengths. -/
theorem parityBound {ι : Type} [Fintype ι] (H U w : ι → ℝ) (fee base : ℝ)
    (wpos : ∀ i, 0 ≤ w i) (unit : ∑ i, w i = 1)
    (cut : ∀ i, 4 ≤ H i + 2 * U i)
    (missing : 2 * ∑ i, w i * U i ≤ fee - base) :
    4 + base ≤ (∑ i, w i * H i) + fee := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    show 4*w i ≤ w i * H i + 2*(w i * U i) by
      nlinarith [mul_le_mul_of_nonneg_left (cut i) (wpos i)])
  rw [← mul_sum, unit, sum_add_distrib, ← mul_sum] at h
  linarith

/-- Maximum perturbation from the ideal support after normalizing OPT-LP. -/
theorem support {m : ℕ} (r : Row m) :
    (∑ i, |r.w i - Row.h m|) + (|r.a - Row.h m| + |r.b - Row.h m|) ≤
      3 * m * r.δ := by
  have p : (1 : ℝ) ≤ m := by exact_mod_cast r.pos
  linarith [r.arms,r.variation,mul_le_mul_of_nonneg_right p r.slack]

/-- The interior example has strict slack on each free pair. -/
theorem interior (x y : ℝ) (x0 : 0 < x) (x1 : x < 1) (y0 : 0 < y) (y1 : y < 1) :
    |x-y| < x+y-2*x*y ∧ x+y-2*x*y < min (x+y) (2-x-y) := by
  rw [abs_lt,lt_min_iff]
  have t := mul_pos x0 (sub_pos.mpr y1)
  have u := mul_pos y0 (sub_pos.mpr x1)
  have v := mul_pos (sub_pos.mpr x1) (sub_pos.mpr y1)
  constructor <;> constructor <;> nlinarith [mul_pos x0 y0]
end Lanes
#print axioms Lanes.Row.rigid
#print axioms Lanes.cross
#print axioms Lanes.exact
#print axioms Lanes.parityBound
#print axioms Lanes.support
#print axioms Lanes.interior
