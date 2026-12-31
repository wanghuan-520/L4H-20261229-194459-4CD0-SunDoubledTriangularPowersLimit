import Target
import Mathlib

namespace SunTri

theorem abs_base {c : ℤ} (hc : c ≡ 3 [ZMOD 8] ∨ c ≡ -3 [ZMOD 8]) :
    3 ≤ |c| := by
  by_contra! h
  obtain ⟨lo,hi⟩ := abs_lt.mp h
  rcases hc with hc | hc
  · have hm : c % 8 = 3 := hc
    omega
  · have hm : c % 8 = 5 := hc
    omega

theorem twice_tri (n : ℕ) : 2 * (n * (n-1) / 2) = n * (n-1) := by
  have hmod : n * (n-1) % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [h]
    · have hs : (n-1)%2=0 := by omega
      simp [hs]
  omega

theorem tri_strict {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    i * (i-1) / 2 < j * (j-1) / 2 := by
  have h1 : i*(i-1) < j*(j-1) :=
    calc
      i*(i-1) ≤ i*(j-1) := Nat.mul_le_mul_left i (by omega)
      _ < j*(j-1) := Nat.mul_lt_mul_of_pos_right hij (by omega)
  have hi' := twice_tri i
  have hj' := twice_tri j
  omega

theorem value_ne {c : ℤ} (hc : 3 ≤ |c|) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    sunTriValue c i ≠ sunTriValue c j := by
  intro he
  have ha := congrArg abs he
  simp only [sunTriValue, abs_mul, abs_of_nonneg (show (0:ℤ) ≤ 2 by decide), abs_pow] at ha
  have hpow := (pow_right_strictMono₀ (show (1:ℤ) < |c| by omega)) (tri_strict hi hij)
  change |c| ^ (i*(i-1)/2) < |c| ^ (j*(j-1)/2) at hpow
  omega

theorem exists_least (c : ℤ) (hc : 3 ≤ |c|) (n : ℕ) :
    ∃ m, sunTriLeast c n m := by
  classical
  let bound := 1 + ∑ j ∈ Finset.range (n+1), (sunTriValue c j).natAbs
  let modulus := 2 * bound
  have hm : 0 < modulus := by dsimp [modulus,bound]; omega
  have sep : sunTriMod c n modulus := by
    refine ⟨hm, ?_⟩
    intro i j hi hij hj h
    have hi_mem : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    have hj_mem : j ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    have bi := Finset.single_le_sum (fun x _ => Nat.zero_le ((sunTriValue c x).natAbs)) hi_mem
    have bj := Finset.single_le_sum (fun x _ => Nat.zero_le ((sunTriValue c x).natAbs)) hj_mem
    have hi_abs : |sunTriValue c i| < (bound : ℤ) := by
      rw [← Int.natCast_natAbs]
      have h : (sunTriValue c i).natAbs < bound := by dsimp [bound]; omega
      exact_mod_cast h
    have hj_abs : |sunTriValue c j| < (bound : ℤ) := by
      rw [← Int.natCast_natAbs]
      have h : (sunTriValue c j).natAbs < bound := by dsimp [bound]; omega
      exact_mod_cast h
    have hsmall : |sunTriValue c j-sunTriValue c i| < (modulus : ℤ) := by
      have habs := abs_sub_le (sunTriValue c j) 0 (sunTriValue c i)
      simp only [sub_zero, zero_sub, abs_neg] at habs
      dsimp [modulus]
      omega
    have hd := Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp h)
    have hnz : (sunTriValue c j-sunTriValue c i).natAbs ≠ 0 := by
      simpa [sub_eq_zero] using (value_ne hc hi hij).symm
    have hbig := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hd
    rw [← Int.natCast_natAbs] at hsmall
    exact (not_lt_of_ge (by exact_mod_cast hbig)) hsmall
  let hex : ∃ m, sunTriMod c n m := ⟨modulus,sep⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hd => Nat.find_min' hex hd⟩

theorem exists_least_in_source_domain (c : ℤ)
    (hc : c ≡ 3 [ZMOD 8] ∨ c ≡ -3 [ZMOD 8]) (n : ℕ) :
    ∃ m, sunTriLeast c n m := exists_least c (abs_base hc) n

#print axioms exists_least_in_source_domain
end SunTri
