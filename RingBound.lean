import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- Ring of square interfaces. Upper bound from the three averaged walks.
   Lower bound certificates use integer counts on expanded support walks. -/
namespace RingBound

theorem envelope (s a b g h r : ℝ) (hp : 0 ≤ h) (h1 : h ≤ 1)
    (turn : r*g ≤ b-a)
    (same : g ≤ s + a - h*s)
    (coin : g ≤ s + (a-h*s)/2) :
    (2+2*h+r)*g ≤ 2*s+a+b := by
  linarith [mul_le_mul_of_nonneg_left same (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_left coin hp]

theorem ratio (s a b opt m n : ℝ) (hm : 2 ≤ m) (hn : 3 ≤ n)
    (turn : opt ≤ 2*s+a+b+(1-2/n)*(b-a))
    (same : opt ≤ 3*s+2*a+b-2/m*s)
    (coin : opt ≤ 3*s+3*a/2+b-s/m) :
    opt ≤ (1+1/(2+4/m+n/(n-2)))*(2*s+a+b) := by
  have mp : 0 < m := by linarith
  have np : 0 < n := by linarith
  have nm : 0 < n-2 := by linarith
  have rp : 0 < n/(n-2) := by positivity
  have hp : 0 < 2/m := by positivity
  have h1 : 2/m ≤ 1 := (div_le_one mp).mpr hm
  have u := mul_le_mul_of_nonneg_left turn rp.le
  have eq : n/(n-2)*(1-2/n) = 1 := by field_simp
  have t : n/(n-2)*(opt-(2*s+a+b)) ≤ b-a := by
    rw [mul_add,← mul_assoc,eq,one_mul] at u
    linarith
  have h := envelope s a b (opt-(2*s+a+b)) (2/m) (n/(n-2))
    hp.le h1 t (by linarith) (by
      rw [show 2/m*s = 2*(s/m) by ring]; linarith)
  have den : 0 < 2+4/m+n/(n-2) := by positivity
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ den).mpr
  rw [show 4/m = 2*(2/m) by ring]
  linarith

theorem below (m n : ℝ) (hm : 2 ≤ m) (hn : 3 ≤ n) :
    1+1/(2+4/m+n/(n-2)) < (4:ℝ)/3 := by
  have mp : 0 < m := by linarith
  have nm : 0 < n-2 := by linarith
  have r : 1 < n/(n-2) := (one_lt_div nm).mpr (by linarith)
  have a : 0 < 4/m := by positivity
  have den : 0 < 2+4/m+n/(n-2) := by linarith
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ den]
  linarith

/-- A lane in an odd-crossing walk. k and l count cross incidences.
If an even rail breaks, each end needs a rung or surplus crossings.
If intact it must attach somewhere. -/
theorem odd_lane (m even odd a b k l : ℕ)
    (oddLen : m ≤ odd) (k1 : 1 ≤ k) (l1 : 1 ≤ l)
    (shape : (2*m ≤ even ∧ (0 < a+b ∨ 3 ≤ k ∨ 3 ≤ l)) ∨
      (2*m ≤ even+2 ∧ (0 < a ∨ 3 ≤ k) ∧ (0 < b ∨ 3 ≤ l))) :
    3*m+4 ≤ even+odd+2*(a+b)+k+l := by omega

/-- For either rail of an even-crossing walk, missing a gate with no
rung forces a full doubled rail. flags mark uncovered ends. -/
theorem even_rail (m length left right : ℕ) (hm : 2 ≤ m) (hl : left ≤ 1) (hr : right ≤ 1)
    (len : m ≤ length) (force : 0 < left+right → 2*m ≤ length) :
    m+left+right ≤ length := by omega

theorem even_total (m n steps rungs crosses : ℕ) (w : ℝ) (_hn : 3 ≤ n)
    (price : ((n:ℝ)-2)*w = n*(m:ℝ)) (nw : 0 ≤ w)
    (len : 2*n*m ≤ steps)
    (cut : 2*n ≤ crosses ∨ (2*n ≤ crosses+2 ∧ 2*n*m+4 ≤ steps+2*rungs)) :
    3*(n:ℝ)*m + 4*n + n*w ≤ steps+2*(rungs:ℝ)+(2+w)*crosses := by
  have s : 2*(n:ℝ)*m ≤ steps := by exact_mod_cast len
  have p : (0:ℝ) ≤ rungs := by positivity
  have q : (0:ℝ) ≤ 2+w := by linarith
  rcases cut with h|⟨h,g⟩
  · have c : 2*(n:ℝ) ≤ crosses := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left c q]
  · have c : 2*(n:ℝ) ≤ (crosses:ℝ)+2 := by exact_mod_cast h
    have y : 2*(n:ℝ)*m+4 ≤ (steps:ℝ)+2*rungs := by exact_mod_cast g
    linarith [mul_le_mul_of_nonneg_left c q]

theorem odd_total (m n steps rungs crosses : ℕ) (w : ℝ) (nw : 0 ≤ w)
    (cut : n ≤ crosses) (h : 3*n*m+4*n ≤ steps+2*rungs+2*crosses) :
    3*(n:ℝ)*m + 4*n + n*w ≤ steps+2*(rungs:ℝ)+(2+w)*crosses := by
  have c : (n:ℝ) ≤ crosses := by exact_mod_cast cut
  have s : 3*(n:ℝ)*m+4*n ≤ (steps:ℝ)+2*rungs+2*crosses := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right c nw]

end RingBound
#print axioms RingBound.ratio
#print axioms RingBound.below
#print axioms RingBound.odd_lane
#print axioms RingBound.even_rail
#print axioms RingBound.even_total
#print axioms RingBound.odd_total

namespace RingBound
open Finset
theorem rail_load {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (size : 2 ≤ Fintype.card ι) (cuts : ∀ i j, i ≠ j → 2 ≤ f i + f j) :
    (Fintype.card ι : ℝ) ≤ ∑ i, f i := by
  let n : ℝ := Fintype.card ι
  have h (i : ι) : (n-1)*2 ≤ (n-1)*f i + (∑ j, f j) - f i := by
    have p := sum_le_sum (s := univ.erase i) (fun j hj => cuts i j (mem_erase.mp hj).1.symm)
    rw [sum_add_distrib,sum_const,sum_const,card_erase_of_mem (mem_univ i),card_univ,
      nsmul_eq_mul,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one,
      sum_erase_eq_sub (mem_univ i)] at p
    unfold n
    linarith
  have b := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_sub_distrib,sum_add_distrib,sum_const,sum_const,card_univ,
    nsmul_eq_mul,nsmul_eq_mul,← mul_sum] at b
  have pos : 0 < n-1 := by
    have t : (2 : ℝ) ≤ n := by unfold n; exact_mod_cast size
    linarith
  apply le_of_mul_le_mul_left _ pos
  unfold n at *
  linarith

theorem lp_lower (rails gates crosses w m n : ℝ) (nw : 0 ≤ w)
    (step : 2*n*m ≤ rails) (gate : 2*n ≤ gates) (cross : n ≤ crosses) :
    n*(2*m+4+w) ≤ rails + 2*gates + w*crosses := by
  linarith [mul_le_mul_of_nonneg_left cross nw]

theorem witness (m n : ℝ) (hm : 2 ≤ m) (hn : 3 ≤ n) :
    let w := n*m/(n-2)
    (3*m+4+w)/(2*m+4+w) = 1+1/(2+4/m+n/(n-2)) := by
  have mp : 0 < m := by linarith
  have np : 0 < n := by linarith
  have nm : 0 < n-2 := by linarith
  dsimp
  have pos : 0 < 2*m+4+n*m/(n-2) := by positivity
  have d : 0 < 2+4/m+n/(n-2) := by positivity
  rw [div_eq_iff pos.ne']
  have eq : 2*m+4+n*m/(n-2) = (2+4/m+n/(n-2))*m := by field_simp; ring
  rw [add_mul,one_mul, show 1 / (2+4/m+n/(n-2)) * (2*m+4+n*m/(n-2)) = m by
    rw [eq,← mul_assoc,one_div,inv_mul_cancel₀ d.ne',one_mul]]
  ring
end RingBound
#print axioms RingBound.rail_load
#print axioms RingBound.lp_lower
#print axioms RingBound.witness
