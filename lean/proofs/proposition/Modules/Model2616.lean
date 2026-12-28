import Generic2615
/- Power lifting adapted from TrureTuring DesignatedSummandCongruence.lean (Apache-2.0), 6ee3379567ac4e527340b740fc717b75dc995b30. -/
namespace OddCount
open PowerSeries Finset D5.S3.Combinatorics.PowerSeries.DyadicDilation YaqubiMirzavaziri62
variable (F H E W : PowerSeries ℤ)
variable (FH : F * H = 1)
variable (odd_eq : G = F * expand 2 (by decide) H)
variable (odd_square : G^2 = expand 2 (by decide) (E * H^2) +
    2 * PowerSeries.X * expand 2 (by decide) (W * H^2))
variable (W_support : ∀ n, (4 : ℤ) ∣ coeff (2*n+1) W)
private theorem reduce_power_after_even_multiple (A B : PowerSeries ℤ) (j t : ℕ)
    (h : C (2 : ℤ) ∣ A-B) :
    reduce (2^(j+1)) (A^(2^j*t)) = reduce (2^(j+1)) (B^(2^j*t)) := by
  have h' : (2 : PowerSeries ℤ) ∣ A-B := by simpa only [map_ofNat] using h
  have hh := (map_mod_eq_iff (2^(j+1)) (A^(2^j)) (B^(2^j))).2
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat] using
      dvd_sub_pow_of_dvd_sub (p := 2) h' j)
  change reduce (2^(j+1)) _ = reduce (2^(j+1)) _ at hh
  simpa only [pow_mul, map_pow] using congrArg (fun z => z^t) hh

include odd_square
theorem A_mod : reduce 2 (E * (H : PowerSeries ℤ)^2) = reduce 2 G := by
  have h := reduce_lift G 0 0
  change reduce 2 (G^2) = reduce 2 ((expand 2 (by decide) (R := ℤ)) (G^1)) at h
  rw [odd_square,pow_one,map_add,map_mul (reduce 2) (2 * PowerSeries.X) _,map_mul (reduce 2) 2 _,map_ofNat,
    show (2 : PowerSeries (ZMod 2)) = 0 by rw [← map_ofNat C 2,show (2:ZMod 2) = 0 by decide,map_zero],
    zero_mul,zero_mul,add_zero,reduce,map_expand,map_expand] at h
  ext n
  simpa only [coeff_expand_mul,reduce] using congrArg (coeff (2*n)) h

theorem A_square : reduce 4 ((E * (H : PowerSeries ℤ)^2)^2) = reduce 4 (G^2) := by
  have h := (map_mod_eq_iff 2 (E * (H : PowerSeries ℤ)^2) G).mp (A_mod H E W odd_square)
  exact reduce_power_after_even_multiple (E * (H : PowerSeries ℤ)^2) G 1 1
    (by simpa only [Nat.cast_ofNat] using h)

include odd_eq FH W_support in
theorem oddV (n : ℕ) : (4 : ℤ) ∣ coeff (2*n+1) ((W * (H : PowerSeries ℤ)^2) * (E * (H : PowerSeries ℤ)^2)^2) := by
  apply (coeff_reduce_eq_zero 4 _ _).mp
  rw [map_mul,A_square H E W odd_square,← map_mul]
  have eq : (W * (H : PowerSeries ℤ)^2) * G^2 = (expand 2 (by decide) (R := ℤ)) ((H : PowerSeries ℤ)^2) * W := by
    rw [odd_eq,mul_pow,← map_pow]
    calc
      _ = (expand 2 (by decide) (R := ℤ)) ((H : PowerSeries ℤ)^2) * W * ((F : PowerSeries ℤ)*H)^2 := by ring
      _ = _ := by rw [FH,one_pow,mul_one]
  rw [eq, map_mul,reduce,map_expand]
  apply coeff_mul_dilated_zero
  intro j hj
  have he : j = 2*(j/2)+1 := by omega
  rw [he]
  exact (coeff_reduce_eq_zero 4 _ _).mpr (W_support _)
theorem sixExp : G^6 = (expand 2 (by decide) (R := ℤ)) ((E * (H : PowerSeries ℤ)^2)^3) + 6 * PowerSeries.X * (expand 2 (by decide) (R := ℤ)) ((W * (H : PowerSeries ℤ)^2) * (E * (H : PowerSeries ℤ)^2)^2) +
      12 * (expand 2 (by decide) (R := ℤ)) (PowerSeries.X * (W * (H : PowerSeries ℤ)^2)^2*(E * (H : PowerSeries ℤ)^2)) + 8 * (PowerSeries.X^3 * (expand 2 (by decide) (R := ℤ)) ((W * (H : PowerSeries ℤ)^2)^3)) := by
  rw [show G^6 = (G^2)^3 by ring,odd_square]
  simp only [map_mul,map_pow,expand_X]
  ring

include odd_eq FH W_support in
theorem sixBase (n : ℕ) : (8:ℤ) ∣ coeff (4*n+3) (G^6) := by
  rw [sixExp H E W odd_square, map_add,map_add,map_add,
      coeff_expand_of_not_dvd 2 _ _ (by omega),
      zero_add,show (12 : PowerSeries ℤ) = C (12:ℤ) by simp, coeff_C_mul,
      coeff_expand_of_not_dvd 2 _ _ (by omega),mul_zero,add_zero,
      show (8 : PowerSeries ℤ) = C (8:ℤ) by simp,coeff_C_mul]
  apply dvd_add _ (dvd_mul_right _ _)
  rw [mul_assoc,show (6 : PowerSeries ℤ) = C (6:ℤ) by simp,coeff_C_mul,
    show 4*n+3 = 2*(2*n+1)+1 by omega,coeff_succ_X_mul,coeff_expand_mul]
  obtain ⟨t,ht⟩ := oddV F H E W FH odd_eq odd_square W_support n
  exact ⟨3*t,by rw [ht]; ring⟩
include W_support in
theorem twoBase (n : ℕ) : (4:ℤ) ∣ coeff (4*n+3) (G^2) := by
  rw [odd_square,map_add,coeff_expand_of_not_dvd 2 _ _ (by omega),zero_add,mul_assoc,
    show (2 : PowerSeries ℤ) = C (2:ℤ) by simp,coeff_C_mul,
    show 4*n+3 = 2*(2*n+1)+1 by omega,coeff_succ_X_mul,coeff_expand_mul]
  refine mul_dvd_mul_left (2:ℤ) (show (2:ℤ) ∣ _ from ?_)
  apply (coeff_reduce_eq_zero 2 _ _).mp
  have h2h : reduce 2 ((H : PowerSeries ℤ)^2) = reduce 2 (expand 2 (by decide) (H^1)) := reduce_lift H 0 0
  rw [mul_comm W,map_mul,h2h,reduce,map_expand]
  apply coeff_mul_dilated_zero
  intro i hi
  change i % 2 = (2*n+1) % 2 at hi
  rw [show i = 2*(i/2)+1 by omega]
  exact (coeff_reduce_eq_zero 2 _ _).mpr (dvd_trans (by decide : (2:ℤ) ∣ 4) (W_support _))

end OddCount
