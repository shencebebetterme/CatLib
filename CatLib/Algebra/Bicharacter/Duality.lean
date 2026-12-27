/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The cyclic decomposition argument is adapted from quantum-topology
4934c65, Lemmas/TambaraYamagami/Bicharacter.lean.
-/
module

public import CatLib.Algebra.Bicharacter
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Symmetric dualities on finite abelian groups -/

@[expose] public section
noncomputable section
namespace CatLib.IsNondegenerateBicharacter
variable {A k : Type*} [AddCommGroup A] [Finite A] [Field k] [IsAlgClosed k] [CharZero k]

/-- Nondegenerate symmetric bicharacters are precisely symmetric
identifications of the group with its character group. -/
def dualityEquiv :
    {χ : A → A → kˣ // IsNondegenerateBicharacter χ} ≃
      {φ : Multiplicative A ≃* (Multiplicative A →* kˣ) // ∀ a b, φ a b = φ b a} where
  toFun χ := by
    let := χ.property
    let f : Multiplicative A →* Multiplicative A →* kˣ := MonoidHom.mk'
      (fun a => MonoidHom.mk' (fun b => χ.val a.toAdd b.toAdd)
        (fun b c => IsSymmetricBicharacter.map_add_right (χ := χ.val) _ _ _))
      (fun a b => MonoidHom.ext fun c =>
        IsSymmetricBicharacter.map_add_left (χ := χ.val) _ _ _)
    have inj : Function.Injective f := by
      rw [injective_iff_map_eq_one]
      intro a ha
      apply Multiplicative.toAdd.injective
      exact χ.property.eq_zero_of_forall_eq_one a.toAdd
        (fun b => DFunLike.congr_fun ha (Multiplicative.ofAdd b))
    let : NeZero ((Monoid.exponent (Multiplicative A) : ℕ) : k) :=
      ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
    have bij := (Nat.bijective_iff_injective_and_card f).mpr
      ⟨inj,(CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ k).symm⟩
    exact ⟨MulEquiv.ofBijective f bij, fun a b =>
      IsSymmetricBicharacter.symm (χ := χ.val) a.toAdd b.toAdd⟩
  invFun φ := by
    refine ⟨fun a b => φ.val (Multiplicative.ofAdd a) (Multiplicative.ofAdd b), ?_⟩
    refine { toIsSymmetricBicharacter := ?_, eq_zero_of_forall_eq_one := ?_ }
    · constructor
      · intro a b c
        rw [ofAdd_add, map_mul, MonoidHom.mul_apply]
      · intro a b c
        rw [ofAdd_add, map_mul]
      · exact fun a b => φ.property _ _
    · intro a h
      apply Multiplicative.ofAdd.injective
      apply φ.val.injective
      rw [ofAdd_zero, map_one]
      exact MonoidHom.ext fun b => h b.toAdd
  left_inv _ := rfl
  right_inv φ := by
    apply Subtype.ext
    exact MulEquiv.ext fun a => MonoidHom.ext fun b => rfl

/-- A product of the standard cyclic pairings gives a symmetric
nondegenerate bicharacter on any finite abelian group. -/
theorem exists_pairing (A k : Type*) [AddCommGroup A] [Finite A]
    [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ χ : A → A → kˣ, IsNondegenerateBicharacter χ := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite (Multiplicative A)
  have hne : ∀ i, NeZero (n i) := fun i => ⟨(lt_trans Nat.zero_lt_one (hn i)).ne'⟩
  have hprim : ∀ i, ∃ ζ : kˣ, IsPrimitiveRoot ζ (n i) := by
    intro i
    have : NeZero ((n i : ℕ) : k) := ⟨by exact_mod_cast (hne i).ne⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k (n i)
    exact ⟨(hζ.isUnit (hne i).ne).unit, IsPrimitiveRoot.coe_units_iff.mp (by simpa using hζ)⟩
  choose ζ hζ using hprim
  let ψ : ∀ i, AddChar (ZMod (n i)) kˣ := fun i => AddChar.zmodChar (n i) (hζ i).pow_eq_one
  have hψ : ∀ i a, ψ i a = 1 ↔ a = 0 := fun i a =>
    (AddChar.zmodChar_primitive_of_primitive_root (n i) (hζ i)).zmod_char_eq_one_iff (n i) a
  let χ (a b : A) := ∏ i, ψ i ((e (Multiplicative.ofAdd a) i).toAdd *
    (e (Multiplicative.ofAdd b) i).toAdd)
  refine ⟨χ, ?_⟩
  refine { toIsSymmetricBicharacter := ?_, eq_zero_of_forall_eq_one := ?_ }
  · constructor
    · intro a b c
      simp only [χ, ofAdd_add, map_mul, Pi.mul_apply, toAdd_mul, add_mul,
        AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
    · intro a b c
      simp only [χ, ofAdd_add, map_mul, Pi.mul_apply, toAdd_mul, mul_add,
        AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
    · exact fun _ _ => Finset.prod_congr rfl fun _ _ => congrArg _ (mul_comm _ _)
  · intro a ha
    apply Multiplicative.ofAdd.injective
    rw [ofAdd_zero, ← e.map_eq_one_iff]
    funext i
    have h := ha (e.symm (Pi.mulSingle i (Multiplicative.ofAdd 1))).toAdd
    simp only [χ, ofAdd_toAdd, e.apply_symm_apply] at h
    rw [Finset.prod_eq_single i] at h
    · simpa using (hψ i _).mp h
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj]
      simp
    · exact fun h => absurd (Finset.mem_univ i) h

end CatLib.IsNondegenerateBicharacter
