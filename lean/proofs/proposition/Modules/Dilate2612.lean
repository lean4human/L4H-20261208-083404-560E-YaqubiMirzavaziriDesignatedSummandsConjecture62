import Plain2612
import D5.S3.Arith.ModularForms.DesignatedSummandEtaDissection
namespace OddCount
open PowerSeries
open D5.S3.Combinatorics.Partitions.DesignatedSummands
open D5.S3.Combinatorics.PowerSeries.DilatedEulerProduct
open D5.S3.Arith.ModularForms.DesignatedSummandEtaDissection
open D5.S3.Combinatorics.PowerSeries.DyadicDilation
theorem odd_eq : G = F * expand 2 (by decide) (H : PowerSeries ℤ) := by
  have s := split (tendsto_expand_discrete 2 (by decide))
  rw [full_eq] at s
  calc
    G = G * expand 2 (by decide) ((F : PowerSeries ℤ) * H) := by rw [FH,map_one,mul_one]
    _ = _ := by rw [map_mul,← mul_assoc,← s]
theorem odd_square : G^2 = expand 2 (by decide) (E * H^2) +
    2 * PowerSeries.X * expand 2 (by decide) (W * H^2) := by
  rw [odd_eq,mul_pow,F_square]
  simp only [map_mul,map_pow]
  ring
end OddCount
