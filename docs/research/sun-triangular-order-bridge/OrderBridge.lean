import ModulusLower
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace SunTri

abbrev triangular (k : ℕ) : ℕ := k * (k - 1) / 2

/-- The unit part contributes precisely a congruence on the triangular exponents. -/
theorem unit_part {c : ℤ} {u i j : ℕ} (g : (ZMod u)ˣ)
    (hg : (g : ZMod u) = (c : ZMod u)) :
    c ^ triangular i ≡ c ^ triangular j [ZMOD (u : ℤ)] ↔
      triangular i ≡ triangular j [MOD orderOf g] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [← hg, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    Units.val_inj, pow_eq_pow_iff_modEq]

/-- The nonunit part may be discarded on any pair where both powers vanish there. -/
theorem split_tail {c : ℤ} {u v i j : ℕ} (g : (ZMod u)ˣ)
    (hg : (g : ZMod u) = (c : ZMod u)) (huv : u.Coprime v)
    (hi : (v : ℤ) ∣ c ^ triangular i) (hj : (v : ℤ) ∣ c ^ triangular j) :
    c ^ triangular i ≡ c ^ triangular j [ZMOD ((u * v : ℕ) : ℤ)] ↔
      triangular i ≡ triangular j [MOD orderOf g] := by
  rw [← unit_part g hg, Int.modEq_iff_dvd, Int.modEq_iff_dvd, Nat.cast_mul]
  constructor
  · exact fun h => (dvd_mul_right (u : ℤ) (v : ℤ)).trans h
  · intro h
    exact (Nat.isCoprime_iff_coprime.mpr huv).mul_dvd h (dvd_sub hj hi)

theorem doubled_split_tail {c : ℤ} {u v i j : ℕ} (g : (ZMod u)ˣ)
    (hg : (g : ZMod u) = (c : ZMod u)) (huv : u.Coprime v)
    (hi : (v : ℤ) ∣ c ^ triangular i) (hj : (v : ℤ) ∣ c ^ triangular j) :
    sunTriValue c i ≡ sunTriValue c j [ZMOD ((2 * (u * v) : ℕ) : ℤ)] ↔
      triangular i ≡ triangular j [MOD orderOf g] := by
  simp only [sunTriValue, Nat.cast_mul, Nat.cast_ofNat]
  rw [Int.ModEq.mul_left_cancel_iff' (by decide : (2 : ℤ) ≠ 0)]
  simpa only [Nat.cast_mul] using split_tail g hg huv hi hj

theorem odd_split_tail {c : ℤ} {u v i j : ℕ} (g : (ZMod u)ˣ)
    (hg : (g : ZMod u) = (c : ZMod u)) (huv : u.Coprime v)
    (hodd : Odd (u * v))
    (hi : (v : ℤ) ∣ c ^ triangular i) (hj : (v : ℤ) ∣ c ^ triangular j) :
    sunTriValue c i ≡ sunTriValue c j [ZMOD ((u * v : ℕ) : ℤ)] ↔
      triangular i ≡ triangular j [MOD orderOf g] := by
  rw [← split_tail g hg huv hi hj, ← ZMod.intCast_eq_intCast_iff,
    ← ZMod.intCast_eq_intCast_iff]
  unfold sunTriValue
  push_cast
  have htwo : IsUnit (2 : ZMod (u*v)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (u*v)).mpr (Nat.coprime_two_left.mpr hodd)
  exact ⟨htwo.mul_left_cancel, congrArg _⟩

/-- One vanishing exponent suffices for all greater exponents. -/
theorem dvd_power_from {c : ℤ} {v : ℕ} {bound exponent : ℕ}
    (h : (v : ℤ) ∣ c ^ bound) (hle : bound ≤ exponent) :
    (v : ℤ) ∣ c ^ exponent := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add]
  exact h.trans (dvd_mul_right _ _)

#print axioms unit_part
#print axioms split_tail
#print axioms doubled_split_tail
#print axioms odd_split_tail
#print axioms dvd_power_from
end SunTri
