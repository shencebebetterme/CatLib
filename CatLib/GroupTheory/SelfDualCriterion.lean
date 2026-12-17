/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:24:22 +08:00
-/
module

public import CatLib.GroupTheory.ExtensionRefinement

/-! # Recognizing the self-dual subgroup by duality of short exact sequences -/

@[expose] public section
noncomputable section
namespace CatLib
open ExtensionH2 ScalarCocycle Multiplicative
open scoped Classical
universe u
variable {B k : Type u} [CommGroup B] [Field k]
  {j l : scalarCocycles B (B →* kˣ)} {t : B → B → kˣ}
namespace SelfDualExt
variable [Finite B] [IsAlgClosed k] [CharZero k]
  {E : Type*} [CommGroup E] [Finite E] (S : GroupExtension (B →* kˣ) E B)

/-- A duality on the middle group that commutes with both markings.
No symmetry of the resulting pairing is required. -/
def IsSelfDual : Prop :=
  ∃ e : E ≃* (E →* kˣ),
    (∀ χ x, e (S.inl χ) x = χ (S.rightHom x)) ∧
    (∀ χ x, e x (S.inl χ) = χ (S.rightHom x))

theorem criterion (hS : HasAction 1 S) :
    ofAdd (extensionClass hS) ∈ selfDualExt k B ↔ IsSelfDual S := by
  constructor
  · rintro ⟨j,t,h,e⟩
    obtain ⟨σ,d⟩ := exists_section_of_class (law j) hS (congrArg Multiplicative.toAdd e)
    let f := (Crossed.equivOfFactor (law j) hS σ d).symm
    let b (x y : E) := SectionPairing.pairing (j := j) (t := t) (f x) (f y)
    have sym (x y : E) : b x y = b y x := h.pairing_symm _ _
    have mul (x y z : E) : b (x*y) z = b x z * b y z := by
      unfold b
      rw [map_mul,h.pairing_mul]
    let F : E →* E →* kˣ := MonoidHom.mk'
      (fun x => MonoidHom.mk' (b x) (fun y z => by rw [sym,mul,sym y x,sym z x]))
      (fun x y => MonoidHom.ext (mul x y))
    have inj : Function.Injective F := by
      apply (injective_iff_map_eq_one _).mpr
      intro x hx
      apply f.injective
      rw [map_one]
      apply h.nondegenerate
      intro y
      obtain ⟨z,rfl⟩ := f.surjective y
      exact DFunLike.congr_fun hx z
    have left (χ : B →* kˣ) (x : E) : b (S.inl χ) x = χ (S.rightHom x) := by
      unfold b
      rw [f.map_inl,← f.rightHom_map x]
      exact h.pairing_inl χ (f x)
    exact ⟨MulEquiv.ofBijective F ((Nat.bijective_iff_injective_and_card _).mpr
      ⟨inj,(CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity E k).symm⟩),
      left,fun χ x => (sym _ _).trans (left χ x)⟩
  · rintro ⟨e,left,right⟩
    let σ := S.surjInvRightHom
    let j : scalarCocycles B (B →* kˣ) := ⟨factor σ,factor_cocycle hS σ⟩
    let t (x y : B) := e (σ x) (σ y)
    have a (x y z : B) : t x z * t y z = j.val x y z * t (x*y) z := by
      unfold t
      rw [← MonoidHom.mul_apply,← map_mul,factor_spec,map_mul,MonoidHom.mul_apply,
        left,σ.rightHom_section]
    have b (x y z : B) : t x y * t x z = j.val y z x * t x (y*z) := by
      unfold t
      rw [← map_mul,factor_spec,map_mul,right,σ.rightHom_section]
    obtain ⟨u,r⟩ := SectionPairing.symmetrize a b
    exact ⟨j,u,r,rfl⟩

/-- Every class used in the exact sequence is represented by an actual
finite abelian extension with a duality of marked sequences. -/
theorem represented (a : selfDualExt k B) :
    ∃ (D : Type u) (_ : CommGroup D) (_ : Finite D) (T : GroupExtension (B →* kˣ) D B)
      (hT : HasAction 1 T), IsSelfDual T ∧ ofAdd (extensionClass hT) = a.val := by
  obtain ⟨j,t,h,e⟩ := a.property
  let : CommGroup (Crossed (law j)) := { (inferInstance : Group (Crossed (law j))) with
    mul_comm := h.comm }
  let p : Crossed (law j) ≃ (B →* kˣ) × B := ⟨fun x => (x.left,x.right),fun x => ⟨x.1,x.2⟩,
    fun _ => rfl,fun _ => rfl⟩
  let : Finite (B →* kˣ) := Finite.of_equiv B
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity B k).some.symm.toEquiv
  let := Finite.of_equiv _ p.symm
  have eq := (congrArg ofAdd (Crossed.extensionClass_eq_class (law j))).trans e
  exact ⟨_,inferInstance,inferInstance,_,Crossed.hasAction (law j),
    (criterion _ _).mp (eq.symm ▸ a.property),eq⟩

end SelfDualExt
end CatLib
