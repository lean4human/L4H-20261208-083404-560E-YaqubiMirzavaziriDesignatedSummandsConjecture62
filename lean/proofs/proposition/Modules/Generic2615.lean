import Plain2612
import D5.S3.Arith.ModularForms.DesignatedSummandEtaDissection
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Basic
/- Adapted from TrureTuring DesignatedSummandEtaDissection.lean and
DesignatedSummandCongruence.lean, Apache-2.0, 6ee3379567ac4e527340b740fc717b75dc995b30. -/
namespace OddCount
open PowerSeries Finset D5.S3.Combinatorics.PowerSeries.DyadicDilation YaqubiMirzavaziri62
theorem coeff_mul_dilated_zero {R : Type*} [CommRing R] (d n : ℕ) (hd : d ≠ 0)
    (p q : PowerSeries R)
    (hq : ∀ j, j%d = n%d → coeff j q = 0) :
    coeff n (expand d hd p * q) = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have he : i+j=n := mem_antidiagonal.mp hij
  by_cases hi : d ∣ i
  · rw [hq j (by rw [←he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hi, zero_add, Nat.mod_mod]), mul_zero]
  · rw [coeff_expand_of_not_dvd d hd _ hi, zero_mul]

theorem lower_four_divides_k (p : PowerSeries ℤ) (j n : ℕ) {k : ℕ}
    (hk : 2^(j+1) ∣ k) : (2 : ℤ)^(j+1) ∣ coeff (4*n+3) (p^k) := by
  obtain ⟨t,rfl⟩ := hk
  rw [show (2 : ℤ) ^ (j+1) = ((2^(j+1) : ℕ) : ℤ) by simp only [Nat.cast_pow, Nat.cast_ofNat], ← coeff_reduce_eq_zero]
  exact (by rw [reduce_lift_mul p j 0 t]; exact coeff_expand_of_not_dvd _ _ _ (by omega))

theorem incr (j t k n : ℕ)
    (h : ∀ i, (2:ℤ)^(j+1) ∣ coeff (4*i+3) (G^k)) :
    (2:ℤ)^(j+1) ∣ coeff (4*n+3) (G^(2^(j+2)*t+k)) := by
  rw [show (2:ℤ)^(j+1) = ((2^(j+1):ℕ):ℤ) by simp,← coeff_reduce_eq_zero,
      pow_add G _ k,map_mul,reduce_lift_mul G j 1 t]
  apply coeff_mul_dilated_zero
  intro i hi
  change i % 4 = (4*n+3) % 4 at hi
  rw [coeff_reduce_eq_zero,show i = 4*(i/4)+3 by omega]
  simpa using h (i/4)

theorem eightStep (k n : ℕ) (h : ∀ i, (8:ℤ) ∣ coeff (4*i+3) (G^k))
    (hh : ∀ i, (2:ℤ) ∣ coeff (2*i+1) (G^k)) :
    (8:ℤ) ∣ coeff (4*n+3) (G^(k+8)) := by
  rw [pow_add G k 8,mul_comm (G^k)]
  apply (coeff_reduce_eq_zero 8 _ _).mp
  have h8 : reduce 8 (G^8) = reduce 8 (expand 2 (by decide) (G^4)) := reduce_lift G 2 0
  rw [map_mul,h8,reduce,map_expand,coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have he : i+j=4*n+3 := mem_antidiagonal.mp hij
  by_cases hi : 2 ∣ i
  · rw [coeff_expand,ite_eq_left hi,coeff_map,coeff_map,← map_mul]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr
    by_cases h4 : 4 ∣ i
    · rw [show j = 4*(j/4)+3 by omega]
      exact dvd_mul_of_dvd_right (h _) _
    have left : (4:ℤ) ∣ coeff (i/2) (G^4) := by
      apply (coeff_reduce_eq_zero 4 _ _).mp
      have h4g : reduce 4 (G^4) = reduce 4 (expand 2 (by decide) (G^2)) := reduce_lift G 1 0
      rw [h4g,reduce,map_expand]
      exact coeff_expand_of_not_dvd 2 _ _ (by omega)
    rw [show j = 2*(j/2)+1 by omega]
    exact mul_dvd_mul left (hh _)
  rw [coeff_expand_of_not_dvd 2 _ _ hi,zero_mul]
theorem all4 (k n : ℕ) (hk : 0 < k) (_ : 4 ∣ k) : 2 ^ padicValNat 2 k ∣ B k (4*n+3) := by
  generalize he : padicValNat 2 k = e
  cases e with
  | zero => simp
  | succ j =>
    have h := lower_four_divides_k G j n ((padicValNat_dvd_iff_le hk.ne').mpr he.ge)
    rw [← Bcoeff] at h
    exact_mod_cast h
end OddCount
