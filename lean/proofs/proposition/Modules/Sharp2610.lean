import SevenB
namespace OddCount
open PowerSeries YaqubiMirzavaziri62
theorem sevenB (start : prefixEq 7 G (PowerSeries.mk oddInitial))
    (k : ℕ) (hk : k % 16 = 9 ∨ k % 16 = 14) :
    (B k 7 : ZMod 16) = (if k % 16 = 14 then 8 else if k % 32 = 9 then 4 else 12) := by
  let f := Int.castRingHom (ZMod 16)
  have h1 : prefixEq 7 (PowerSeries.map f G)
      (PowerSeries.mk (fun n => ([1,1,2,4,5,8,12,0] : List (ZMod 16))[n]!)) := by
    intro n hn
    rw [coeff_map,start n hn,coeff_mk,coeff_mk]
    interval_cases n <;> decide
  have h := seven _ h1 k hk
  rw [← map_pow,coeff_map,← Bcoeff] at h
  simpa only [f,Int.coe_castRingHom,Int.cast_natCast] using h

theorem miss16 (start : prefixEq 7 G (PowerSeries.mk oddInitial))
    (k : ℕ) (hk : k % 16 = 14) : ¬16 ∣ B k 7 := by
  intro h
  have e := (ZMod.natCast_eq_zero_iff (B k 7) 16).mpr h
  rw [sevenB start k (.inr hk),ite_eq_left hk] at e
  exact absurd e (by decide)

theorem miss8 (start : prefixEq 7 G (PowerSeries.mk oddInitial))
    (k : ℕ) (hk : k % 16 = 9) : ¬8 ∣ B k 7 := by
  intro h
  have e : (2 : ZMod 16) * B k 7 = 0 := by
    rw [← Nat.cast_ofNat (R := ZMod 16) (n := 2),← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact Nat.mul_dvd_mul_left 2 h
  rw [sevenB start k (.inl hk),ite_eq_right (by omega)] at e
  split at e <;> exact absurd e (by decide)
end OddCount
