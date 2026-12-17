/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:11:51 +08:00
-/
module

public import CatLib.TensorCategory.Braided.Twist
public import CatLib.TensorCategory.Condensation.ModuleTensor

/-! # Local (dyslectic) right modules

A module is local when monodromy with the algebra disappears after applying
its action. This condition is stable under relative tensor product. A twist
trivial on the algebra acts on precisely the local modules (DMNO, §3.5).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The action `ρ : M ⊗ A ⟶ M` is local if `ρ ∘ c_{A,M} ∘ c_{M,A} = ρ`. -/
def IsLocalModule (A : C) [MonObj A] : ObjectProperty (RightModules A) :=
  fun M => (doubleBraiding M.A A).hom ≫ M.a = M.a

/-- The category `C_A⁰` of local modules has all right-linear maps between its objects. -/
abbrev LocalModules (A : C) [MonObj A] := (IsLocalModule A).FullSubcategory

variable {A : C} [MonObj A]

/-- The two induced left actions agree exactly when the right module is local. -/
theorem isLocalModule_iff (M : RightModules A) : IsLocalModule A M ↔
    (β_ A M.A).hom ≫ M.a = (β_ M.A A).inv ≫ M.a := by
  rw [← cancel_epi (β_ M.A A).hom]
  simp [IsLocalModule, doubleBraiding]

/-- Trivial ambient monodromy `c_{A,M} c_{M,A} = id` suffices for locality. -/
theorem isLocalModule_of_centralizes (M : RightModules A) (h : Centralizes M.A A) :
    IsLocalModule A M := by
  change (doubleBraiding M.A A).hom = 𝟙 _ at h
  simp [IsLocalModule, h]

/-- Monodromy is natural on the module strand, even for arrows between different carriers. -/
@[reassoc] theorem doubleBraiding_naturality_left {X Y : C} (f : X ⟶ Y) (A : C) :
    f ▷ A ≫ (doubleBraiding Y A).hom = (doubleBraiding X A).hom ≫ f ▷ A := by
  simp [doubleBraiding]

/-- A submodule of a local module is local when its underlying inclusion is monic. -/
theorem isLocalModule_of_mono {M N : RightModules A} (f : M ⟶ N) [Mono f.f]
    (h : IsLocalModule A N) : IsLocalModule A M := by
  apply (cancel_mono f.f).mp
  change ((doubleBraiding M.A A).hom ≫ M.a) ≫ f.f = M.a ≫ f.f
  rw [Category.assoc, ← RightModules.hom_comm A f, ← doubleBraiding_naturality_left_assoc, h]

/-- If the twist of the algebra is trivial, `θ_M` is right-linear iff `M` is local. -/
theorem isLocalModule_iff_twist_linear (t : BraidingTwist C) (ht : t.θ.hom.app A = 𝟙 A)
    (M : RightModules A) : IsLocalModule A M ↔
    t.θ.hom.app M.A ▷ A ≫ M.a = M.a ≫ t.θ.hom.app M.A := by
  let θ := t.θ.hom.app M.A
  have eq := t.θ.hom.naturality M.a
  change M.a ≫ θ = t.θ.hom.app (M.A ⊗ A) ≫ M.a at eq
  rw [t.tensor, ht, tensorHom_id, Category.assoc, ← doubleBraiding_naturality_left_assoc] at eq
  change IsLocalModule A M ↔ θ ▷ A ≫ M.a = M.a ≫ θ
  rw [eq, cancel_epi]
  exact eq_comm

/-- The ambient twist induces a natural automorphism of `Id_{C_A⁰}` with components `θ_M`. -/
def localModuleTwist (t : BraidingTwist C) (ht : t.θ.hom.app A = 𝟙 A) :
    𝟭 (LocalModules A) ≅ 𝟭 (LocalModules A) :=
  NatIso.ofComponents (fun M => (IsLocalModule A).isoMk (Monad.Algebra.isoMk
    (t.θ.app M.obj.A) ((isLocalModule_iff_twist_linear t ht M.obj).mp M.property)))
    (by intro M N f; apply ObjectProperty.hom_ext; apply Monad.Algebra.Hom.ext
        exact t.θ.hom.naturality f.hom.f)

variable [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- The regular module is local and the relative tensor product of local modules is local.
Equivalently both induced left actions agree on `M ⊗_A N`. -/
instance : (IsLocalModule A).IsMonoidal where
  prop_unit := by change ((β_ A A).hom ≫ (β_ A A).hom) ≫ μ[A] = μ[A]; simp
  prop_tensor M N hM hN := by
    let P := RightModules.braidedBimodule (Mon.mk A) M
    let Q := RightModules.braidedBimodule (Mon.mk A) N
    have plus := ObjectProperty.prop_tensor (P₁ := RightModules.inducedLeft (Mon.mk A))
      (P₂ := RightModules.inducedLeft (Mon.mk A)) (Q := RightModules.inducedLeft (Mon.mk A))
      (X₁ := P) (X₂ := Q) (show RightModules.inducedLeft (Mon.mk A) P from rfl)
      (show RightModules.inducedLeft (Mon.mk A) Q from rfl)
    apply (isLocalModule_iff _).2
    apply Eq.trans plus.symm
    have p := (isLocalModule_iff M).mp hM
    have q := (isLocalModule_iff N).mp hN
    have comm := IsCommMonObj.mul_comm' A
    let rev := reverseBraiding C
    let : BraidedCategory C := rev
    let : IsCommMonObj A := ⟨comm⟩
    exact ObjectProperty.prop_tensor (P₁ := RightModules.inducedLeft (Mon.mk A))
      (P₂ := RightModules.inducedLeft (Mon.mk A)) (Q := RightModules.inducedLeft (Mon.mk A))
      (X₁ := P) (X₂ := Q) p q

end CatLib
