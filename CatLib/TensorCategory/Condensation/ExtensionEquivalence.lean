/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 01:05:43 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.Extensions

/-! # Local commutative algebras are commutative algebra extensions

For an extension `u : A → B`, multiplication on `B` is balanced for
the restricted action. Descending it through the quotient gives the inverse
to forgetting a commutative algebra in the local module category (DMNO, §3.6).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits MonObj
set_option backward.isDefEq.respectTransparency false

/-- Associativity descends along a faithful lax monoidal functor when the
two quotient maps from `(FX ⊗ FX) ⊗ FX` are epimorphisms. -/
theorem mul_assoc_of_epiTensorators {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Faithful] [F.LaxMonoidal]
    (X : C) (m : X ⊗ X ⟶ X) [MonObj (F.obj X)]
    [Epi (Functor.LaxMonoidal.μ F (X ⊗ X) X)] [Epi (Functor.LaxMonoidal.μ F X X ▷ F.obj X)]
    (w : Functor.LaxMonoidal.μ F X X ≫ F.map m = μ[F.obj X]) :
    m ▷ X ≫ m = (α_ X X X).hom ≫ X ◁ m ≫ m := by
  open Functor.LaxMonoidal in
    apply F.map_injective
    apply (cancel_epi (Functor.LaxMonoidal.μ F (X ⊗ X) X)).mp
    apply (cancel_epi (Functor.LaxMonoidal.μ F X X ▷ F.obj X)).mp
    simp only [Functor.map_comp]
    rw [← μ_natural_left_assoc, ← comp_whiskerRight_assoc, w,
      Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right_assoc,
      ← whiskerLeft_comp_assoc, w, MonObj.mul_assoc]

namespace LocalModules
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A B : C} [MonObj A] [MonObj B] [IsCommMonObj B]
  (u : A ⟶ B) [IsMonHom u]
local notation "L" => ofExtension u

@[reassoc] theorem extension_leftAction :
    (L).obj.action.braidedLeftAction = u ▷ B ≫ μ[B] := by
  change (β_ A B).hom ≫ B ◁ u ≫ μ[B] = _
  rw [← BraidedCategory.braiding_naturality_left_assoc, IsCommMonObj.mul_comm]

@[reassoc] theorem extension_balanced :
    (L).obj.a ▷ B ≫ μ[B] = (α_ B A B).hom ≫ B ◁ (L).obj.action.braidedLeftAction ≫ μ[B] := by
  rw [extension_leftAction]
  change (B ◁ u ≫ μ[B]) ▷ B ≫ _ = _
  simp only [comp_whiskerRight, Category.assoc, whiskerLeft_comp, MonObj.mul_assoc,
    associator_naturality_middle_assoc]

variable [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- Apply multiplication after descending through the balanced quotient `B ⊗_A B`. -/
def extensionMul : L ⊗ L ⟶ L := by
  let m := RightModules.tensorDesc (L).obj (L).obj μ[B] (extension_balanced u)
  have fac := RightModules.tensorQuotient_desc (L).obj (L).obj μ[B] (extension_balanced u)
  apply (IsLocalModule A).homMk
  refine ⟨m, ?_⟩
  apply (cancel_epi (RightModules.tensorQuotient (L).obj (L).obj ▷ A)).mp
  change _ ≫ m ▷ A ≫ (L).obj.a = _ ≫ ((L).obj ⊗ (L).obj).a ≫ m
  rw [← comp_whiskerRight_assoc, fac, RightModules.tensorQuotient_action_assoc, fac]
  change μ[B] ▷ A ≫ B ◁ u ≫ μ[B] = (α_ B B A).hom ≫ B ◁ (B ◁ u ≫ μ[B]) ≫ μ[B]
  rw [← whisker_exchange_assoc, MonObj.mul_assoc, associator_naturality_right_assoc,
    whiskerLeft_comp, Category.assoc]

/-- The extension map `u` is the unit of the algebra in local modules. -/
def extensionUnit : 𝟙_ (LocalModules A) ⟶ L := by
  apply (IsLocalModule A).homMk
  refine ⟨u, ?_⟩
  change u ▷ A ≫ B ◁ u ≫ μ[B] = μ[A] ≫ u
  rw [IsMonHom.mul_hom, MonoidalCategory.tensorHom_def, Category.assoc]

@[reassoc] theorem extensionMul_fac :
    RightModules.tensorQuotient (L).obj (L).obj ≫ (forget A).map (extensionMul u) = μ[B] :=
  RightModules.tensorQuotient_desc (L).obj (L).obj μ[B] (extension_balanced u)

@[reassoc] theorem quotient_leftUnitor (M : RightModules A) :
    RightModules.tensorQuotient (𝟙_ (RightModules A)) M ≫ (λ_ M).hom.f = M.action.braidedLeftAction := by
  change coequalizer.π _ _ ≫ (colimMap _ ≫ coequalizer.desc _ _) ≫ 𝟙 _ = _
  rw [Category.comp_id, ← Category.assoc]
  change (colimit.ι _ WalkingParallelPair.one ≫ colimMap _) ≫ _ = _
  rw [ι_colimMap, Category.assoc, coequalizer.π_desc]
  change (𝟙 A ▷ M.A) ≫ M.action.braidedLeftAction = _
  simp

/-- The lifted algebra has unit `u` and multiplication induced by `μ_B`. -/
@[instance_reducible] def extensionAlgebra : MonObj L where
  one := extensionUnit u
  mul := extensionMul u
  one_mul := by
    let F := forget A
    apply F.map_injective
    apply (cancel_epi (RightModules.tensorQuotient (𝟙_ (RightModules A)) (L).obj)).mp
    have nat := Functor.LaxMonoidal.μ_natural_left F (extensionUnit u) L
    simp only [F, forget_tensorator] at nat
    rw [Functor.map_comp, ← Category.assoc]
    erw [← nat]
    rw [Category.assoc, extensionMul_fac]
    exact ((extension_leftAction u).symm.trans (quotient_leftUnitor (L).obj).symm)
  mul_one := by
    let F := forget A
    apply F.map_injective
    apply (cancel_epi (RightModules.tensorQuotient (L).obj (𝟙_ (RightModules A)))).mp
    have nat := Functor.LaxMonoidal.μ_natural_right F L (extensionUnit u)
    simp only [F, forget_tensorator] at nat
    rw [Functor.map_comp, ← Category.assoc]
    erw [← nat]
    rw [Category.assoc, extensionMul_fac]
    exact (quotient_rightUnitor A (L).obj).symm
  mul_assoc := by
    let F := forget A
    let : MonObj (F.obj L) := ‹MonObj B›
    let : Epi (Functor.LaxMonoidal.μ F (L ⊗ L) L) := by rw [forget_tensorator]; infer_instance
    let : Epi (Functor.LaxMonoidal.μ F L L ▷ F.obj L) := by rw [forget_tensorator]; infer_instance
    apply mul_assoc_of_epiTensorators F
    rw [forget_tensorator]
    exact extensionMul_fac u

/-- Commutativity of `B` descends to its algebra in local modules. -/
theorem extensionAlgebra_comm : letI := extensionAlgebra u; IsCommMonObj L := by
  let := extensionAlgebra u
  constructor
  apply (forget A).map_injective
  apply (cancel_epi (RightModules.tensorQuotient (L).obj (L).obj)).mp
  change _ ≫ (forget A).map ((β_ L L).hom ≫ extensionMul u) = _
  rw [Functor.map_comp]
  erw [quotient_braiding_assoc A L L, extensionMul_fac]
  exact IsCommMonObj.mul_comm B

/-- The commutative local algebra reconstructed from the extension `u : A → B`. -/
def fromExtension : CommMon (LocalModules A) :=
  { X := L, mon := extensionAlgebra u, comm := extensionAlgebra_comm u }

/-- Lift a bundled commutative algebra under `A` to its local algebra. -/
abbrev liftUnder (D : Under (CommMon.mk A)) : CommMon (LocalModules A) :=
  @fromExtension _ _ _ _ A D.right.X _ _ D.right.comm D.hom.hom.hom D.hom.hom.isMonHom_hom _ _ _ _

/-- Forgetting the lifted algebra returns the given extension via the identity on `B`. -/
def fromExtensionIso (D : Under (CommMon.mk A)) :
    (toExtensions A).obj (liftUnder D) ≅ D := by
  let v : A ⟶ D.right.X := D.hom.hom.hom
  let : IsMonHom v := D.hom.hom.isMonHom_hom
  let T := liftUnder D
  refine Under.isoMk (f := (toExtensions A).obj T) (g := D)
    (CommMon.mkIso (M := (ambientAlgebra A).obj T) (N := D.right) (Iso.refl D.right.X) ?_ ?_) ?_
  · change (Functor.LaxMonoidal.ε (forget A) ≫ v) ≫ 𝟙 _ = η[D.right.X]
    change (((η[A] ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _) ≫ v) ≫ 𝟙 _ = _
    simp only [Category.comp_id]
    exact IsMonHom.one_hom D.hom.hom.hom
  · change μ[((ambientAlgebra A).obj T).X] ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ[D.right.X]
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp, ambientAlgebra_mul]
    exact extensionMul_fac v
  · apply CommMon.hom_ext
    exact Category.comp_id v

/-- An algebra map over A descends to a map of algebras in C_A⁰.
The underlying arrow is the original map B → D. -/
def fromExtensionMap {D : C} [MonObj D] [IsCommMonObj D]
    (v : A ⟶ D) [IsMonHom v] (f : B ⟶ D) [IsMonHom f] (w : u ≫ f = v) :
    fromExtension u ⟶ fromExtension v := by
  let X : Under (CommMon.mk A) := Under.mk
    (CommMon.homMk (A := CommMon.mk A) (B := CommMon.mk B) {hom := u})
  let Y : Under (CommMon.mk A) := Under.mk
    (CommMon.homMk (A := CommMon.mk A) (B := CommMon.mk D) {hom := v})
  let g : X ⟶ Y := Under.homMk (CommMon.homMk {hom := f}) (CommMon.hom_ext _ _ w)
  exact (toExtensionsFullyFaithful A).preimage
    ((fromExtensionIso X).hom ≫ g ≫ (fromExtensionIso Y).inv)

@[simp] theorem forget_fromExtensionMap {D : C} [MonObj D] [IsCommMonObj D]
    (v : A ⟶ D) [IsMonHom v] (f : B ⟶ D) [IsMonHom f] (w : u ≫ f = v) :
    (forget A).map (fromExtensionMap u v f w).hom.hom = f := by
  change 𝟙 B ≫ f ≫ 𝟙 D = f
  simp

/-- Commutative algebras in local modules are equivalent to commutative algebras
under `A`. The forward functor takes the local unit as the extension map. -/
def extensionEquivalence (A : C) [MonObj A] [IsCommMonObj A] :
    CommMon (LocalModules A) ≌ Under (CommMon.mk A) := by
  let F := toExtensions A
  let ff := toExtensionsFullyFaithful A
  let : F.IsEquivalence := {
    faithful := ff.faithful
    full := ff.full
    essSurj := ⟨fun D => ⟨liftUnder D, ⟨fromExtensionIso D⟩⟩⟩ }
  exact F.asEquivalence

end LocalModules
end CatLib
