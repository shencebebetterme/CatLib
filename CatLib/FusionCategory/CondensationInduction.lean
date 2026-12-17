/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:52:33 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.InductionCentralizer
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Center.NondegeneratePairs
public import CatLib.TensorCategory.Condensation.FiniteModules

/-! # Full faithfulness of central induction

For connected commutative `A` in a nondegenerate braided fusion category,
`Hom(X⁻,Y⁻ ⊗ A⁺) ≅ Hom(X,Y)`. Adjunction and central descent make the
central lift of free induction fully faithful. See DMNO, §3.8.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralCondensation
open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj FusionCenter
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
  (A : C) [MonObj A]
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts

/-- If the tensor unit occurs in an algebra `A`, its unit `η : 𝟙 → A` is monic. -/
theorem mono_unit_of_finrank_pos (pos : 0 < Module.finrank k (𝟙_ C ⟶ A)) : Mono η[A] := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  apply mono_of_nonzero_from_simple
  intro zero
  let : Nontrivial (𝟙_ C ⟶ A) := Module.nontrivial_of_finrank_pos pos
  obtain ⟨g, hg⟩ := exists_ne (0 : 𝟙_ C ⟶ A)
  have eq := MonObj.one_mul_hom g
  simp only [zero, MonoidalCategory.tensorHom_def, MonoidalPreadditive.zero_whiskerRight, zero_comp] at eq
  apply hg
  apply (cancel_epi (λ_ (𝟙_ C)).hom).mp
  rw [comp_zero, ← eq]

variable [BraidedCategory C] [IsAlgClosed k] [CharZero k] (nd : IsMugerNondegenerate C)
  (connected : Module.finrank k (𝟙_ C ⟶ A) = 1)

local notation "G" => reverseBraided (A := C)

include nd in
/-- The space of free generators has dimension
`dim Hom(X⁻,Y⁻ ⊗ A⁺) = dim Hom(X,Y) dim Hom(𝟙,A)`. -/
theorem freeGenerator_finrank (X Y : C) :
    Module.finrank k ((G).obj X ⟶ (G).obj Y ⊗ (centralAlgebra A).X) =
      Module.finrank k (𝟙_ C ⟶ A) * Module.finrank k (X ⟶ Y) := by
  let := BraidedFusionCategory.ofExisting k C
  let := fusionCategory_center k C
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let F := Center.ofBraided C
  let u := whiskerRightIso (Functor.Monoidal.εIso F).symm ((G).obj X) ≪≫ λ_ ((G).obj X)
  have e := (Linear.homCongr k u.symm (β_ ((G).obj Y) (centralAlgebra A).X)).finrank_eq
  exact e.trans ((Nondegenerate.braidedPairObjects_hom_finrank (K := k) nd (𝟙_ C) X A Y).trans
    (congrArg (· * Module.finrank k (X ⟶ Y)) (simple_hom_finrank_swap k (𝟙_ C) A).symm))

/-- A map `f : X → Y` induces the generator `η_{Y⁻} ∘ f⁻` of a free central module map. -/
def freeGenerator (X Y : C) : (X ⟶ Y) →ₗ[k] ((G).obj X ⟶ (G).obj Y ⊗ (centralAlgebra A).X) where
  toFun f := (G).map f ≫ (rightModuleMonad (centralAlgebra A).X).η.app ((G).obj Y)
  map_add' f g := by apply Center.ext; exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' a f := by
    apply Center.ext
    change (a • f) ≫ _ = a • (f ≫ _)
    rw [Linear.smul_comp]

include nd connected in
theorem freeGenerator_bijective (X Y : C) : Function.Bijective (freeGenerator k A X Y) := by
  let L := freeGenerator k A X Y
  have inj : Function.Injective L := by
    intro f g h
    have eq := congrArg Center.Hom.f h
    let T := rightModuleMonad (centralAlgebra A).X
    let e := (T.η.app ((G).obj Y)).f
    have formula : e = (ρ_ Y).inv ≫ Y ◁ η[A] := by
      change (((ρ_ ((G).obj Y)).inv ≫ (G).obj Y ◁ η[(centralAlgebra A).X]) : (G).obj Y ⟶ _).f = _
      simp only [Center.comp_f, Center.rightUnitor_inv_f, Center.whiskerLeft_f]
      change (ρ_ Y).inv ≫ Y ◁ (𝟙 _ ≫ η[A]) = _
      rw [Category.id_comp]
    let : Mono η[A] := mono_unit_of_finrank_pos k A (by omega)
    let := (tensorLeftAdjunction Y Yᘁ).isRightAdjoint
    let : Mono (Y ◁ η[A]) := (tensorLeft Y).map_mono _
    let : Mono e := formula ▸ mono_comp _ _
    exact (cancel_mono e).mp eq
  apply And.intro inj
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) _).mp inj
  rw [freeGenerator_finrank k A nd X Y, connected, Nat.one_mul]

variable [IsCommMonObj A]

/-- The functor `X ↦ X⁻ ⊗ A⁺` to local modules in the center is fully faithful
when `C` is nondegenerate and `dim Hom(𝟙,A)=1`. -/
def freeLocalLiftFullyFaithful : (freeLocalLift A).FullyFaithful := by
  let F := freeLocalLift A
  let T := rightModuleMonad (centralAlgebra A).X
  let eqv (X Y : C) : (F.obj X ⟶ F.obj Y) ≃ ((G).obj X ⟶ T.obj ((G).obj Y)) :=
    (Functor.FullyFaithful.ofFullyFaithful (IsLocalModule (centralAlgebra A).X).ι).homEquiv.trans
      (T.adj.homEquiv ((G).obj X) (T.free.obj ((G).obj Y)))
  have factor {X Y : C} (f : X ⟶ Y) : eqv X Y (F.map f) = freeGenerator k A X Y f := by
    change T.adj.homEquiv _ _ (T.free.map ((G).map f)) = _
    simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]
    exact (T.η.naturality ((G).map f)).symm
  let inv (X Y : C) := Equiv.ofBijective (freeGenerator k A X Y) (freeGenerator_bijective k A nd connected X Y)
  exact {
    preimage := fun {X Y} f => (inv X Y).symm (eqv X Y f)
    map_preimage := fun {X Y} f => (eqv X Y).injective ((factor _).trans ((inv X Y).apply_symm_apply _))
    preimage_map := fun {X Y} f => by rw [factor]; exact (inv X Y).symm_apply_apply f }

/-- The central lift of free induction `C → Z(C_A)` is fully faithful. -/
def inductionFullyFaithful [LeftRigidCategory (RightModules A)] : (induction A).FullyFaithful :=
  (freeLocalLiftFullyFaithful k A nd connected).comp (fullyFaithful A)

end CatLib.CentralCondensation

namespace CatLib
open CategoryTheory MonoidalCategory
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] (A : C) [MonObj A] [IsCommMonObj A] [LeftRigidCategory (RightModules A)]

/-- On arrows, central induction acts by `f ↦ f ▷ A`, so it preserves addition. -/
instance CentralCondensation.inductionAdditive : (CentralCondensation.induction A).Additive where
  map_add := by
    intro X Y f g
    apply Center.ext
    apply Monad.Algebra.Hom.ext
    change (f + g) ▷ A = f ▷ A + g ▷ A
    simp

/-- Central induction respects the ground field, `Ind(a • f) = a • Ind(f)`. -/
instance CentralCondensation.inductionLinear : (CentralCondensation.induction A).Linear k where
  map_smul := by
    intro X Y f a
    apply Center.ext
    apply Monad.Algebra.Hom.ext
    change (a • f) ▷ A = a • (f ▷ A)
    simp

/-- The central embedding of local modules is additive on the original module maps. -/
instance LocalModules.centerEmbeddingAdditive : (LocalModules.centerEmbedding A).Additive where
  map_add := by intros; exact Center.ext _ _ rfl

/-- The central embedding sends `a • f` to the same scaled module homomorphism. -/
instance LocalModules.centerEmbeddingLinear : (LocalModules.centerEmbedding A).Linear k where
  map_smul _ _ := Center.ext _ _ rfl

end CatLib
