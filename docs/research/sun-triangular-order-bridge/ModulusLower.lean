import LeastExists

namespace SunTri

theorem card_lower {c : ℤ} {n m : ℕ} (h : sunTriMod c n m) : n ≤ m := by
  let f (i : Fin n) : Fin m :=
    ⟨((sunTriValue c (i.val+1)) % (m : ℤ)).toNat, by
      have hm : (0 : ℤ) < m := by exact_mod_cast h.1
      have hlo := Int.emod_nonneg (sunTriValue c (i.val+1)) (ne_of_gt hm)
      have hhi := Int.emod_lt_of_pos (sunTriValue c (i.val+1)) hm
      omega⟩
  have injective : Function.Injective f := by
    intro i j he
    have emodEq :
        sunTriValue c (i.val+1) % (m : ℤ) =
          sunTriValue c (j.val+1) % (m : ℤ) := by
      have hv := congrArg Fin.val he
      change ((sunTriValue c (i.val+1)) % (m : ℤ)).toNat =
        ((sunTriValue c (j.val+1)) % (m : ℤ)).toNat at hv
      have hm : (0 : ℤ) < m := by exact_mod_cast h.1
      have hi := Int.emod_nonneg (sunTriValue c (i.val+1)) (ne_of_gt hm)
      have hj := Int.emod_nonneg (sunTriValue c (j.val+1)) (ne_of_gt hm)
      omega
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · exact (h.2 _ _ (by omega) (by omega) (by omega) emodEq).elim
    · exact eq
    · exact (h.2 _ _ (by omega) (by omega) (by omega) emodEq.symm).elim
  simpa using Fintype.card_le_of_injective f injective

theorem even_modulus_lower {c : ℤ} {n m : ℕ} (h : sunTriMod c n (2*m)) :
    2*n ≤ 2*m := by
  let v (i : Fin n) : ℤ := c^(i.val.succ*(i.val.succ-1)/2)
  have hm : (0 : ℤ) < m := by have hz := h.1; omega
  let f (i : Fin n) : Fin m := ⟨(v i % (m : ℤ)).toNat, by
    have hlo := Int.emod_nonneg (v i) (ne_of_gt hm)
    have hhi := Int.emod_lt_of_pos (v i) hm
    omega⟩
  have inj : Function.Injective f := by
    intro i j eq
    have hv := congrArg Fin.val eq
    change (v i % (m : ℤ)).toNat = (v j % (m : ℤ)).toNat at hv
    have hi := Int.emod_nonneg (v i) (ne_of_gt hm)
    have hj := Int.emod_nonneg (v j) (ne_of_gt hm)
    have he : v i ≡ v j [ZMOD (m : ℤ)] := by unfold Int.ModEq; omega
    have hmod : 2 * v i ≡ 2 * v j [ZMOD 2 * (m : ℤ)] := he.mul_left'
    have hmod' : sunTriValue c (i.val+1) ≡ sunTriValue c (j.val+1) [ZMOD ((2*m : ℕ) : ℤ)] := by
      simpa only [sunTriValue, v, Nat.cast_mul, Nat.cast_ofNat] using hmod
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt | e | gt
    · exact (h.2 _ _ (by omega) (by omega) (by omega) hmod').elim
    · exact e
    · exact (h.2 _ _ (by omega) (by omega) (by omega) hmod'.symm).elim
  have hcard : n ≤ m := by simpa using Fintype.card_le_of_injective f inj
  omega

#print axioms card_lower
#print axioms even_modulus_lower
end SunTri
