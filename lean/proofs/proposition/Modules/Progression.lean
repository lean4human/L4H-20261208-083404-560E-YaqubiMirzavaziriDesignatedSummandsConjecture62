import Target
import Initial
import Val2610
import Sharp2610
import Model2616
import Sign2611
namespace OddCount
open PowerSeries YaqubiMirzavaziri62 D5.S3.Combinatorics.PowerSeries.DyadicDilation
variable (baseOdd : ∀ n, (4:ℤ) ∣ coeff (4*n+3) G)
variable (twoBase : ∀ n, (4:ℤ) ∣ coeff (4*n+3) (G^2))
variable (sixBase : ∀ n, (8:ℤ) ∣ coeff (4*n+3) (G^6))
include sixBase
theorem fourteen (n : ℕ) : (8:ℤ) ∣ coeff (4*n+3) (G^14) := by
  apply eightStep 6 n sixBase
  intro i
  apply (coeff_reduce_eq_zero 2 _ _).mp
  have hm : reduce 2 (G^6) = expand 2 (by decide) (reduce 2 G ^ 3) := reduce_lift_mul G 0 0 3
  rw [hm]
  exact coeff_expand_of_not_dvd 2 _ _ (by omega)

theorem all6 (k n : ℕ) (hk : k % 8 = 6) : 8 ∣ B k (4*n+3) := by
  have h : (8:ℤ) ∣ coeff (4*n+3) (G^k) := by
    by_cases a : k % 16 = 6
    · rw [show k = 16*(k/16)+6 by omega]
      exact incr 2 _ 6 n sixBase
    rw [show k = 16*(k/16)+14 by omega]
    exact incr 2 _ 14 n (fourteen sixBase)
  rw [← Bcoeff] at h
  exact_mod_cast h

omit sixBase in
include twoBase in
theorem all2 (k n : ℕ) (hk : k % 8 = 2) : 4 ∣ B k (4*n+3) := by
  have h := incr 1 (k/8) 2 n twoBase
  rw [show 2^(1+2)*(k/8)+2 = k by omega,← Bcoeff] at h
  exact_mod_cast h

omit sixBase
include baseOdd
theorem firstBase (i : ℕ) : (4:ℤ) ∣ coeff (4*i+3) (G^1) := by
  rw [pow_one]
  exact baseOdd i

theorem all1 (k n : ℕ) (hk : k % 8 = 1) : 4 ∣ B k (4*n+3) := by
  have h := incr 1 (k/8) 1 n (firstBase baseOdd)
  rw [show 2^(1+2)*(k/8)+1 = k by omega,← Bcoeff] at h
  exact_mod_cast h

theorem all5 (k n : ℕ) (hk : k % 8 = 5) : 2 ∣ B k (4*n+3) := by
  have h := incr 0 (k/4) 1 n (fun i => dvd_trans (by decide : (2:ℤ) ∣ 4) (firstBase baseOdd i))
  rw [show 2^(0+2)*(k/4)+1 = k by omega,← Bcoeff] at h
  exact_mod_cast h


end OddCount
