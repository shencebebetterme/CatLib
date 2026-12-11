module

public import CatLib.TensorCategory.Deequivariantization.RecoveryShift
public import CatLib.TensorCategory.Deequivariantization.RecoveryMonoidal
public import CatLib.TensorCategory.Deequivariantization.DescentMonoidal
public import CatLib.TensorCategory.Equivariantization.Finiteness

/-!
# Equivariant tensor recovery after equivariantization

For an action `T` of `G` on `C`, right translations of the central algebra
`A = Ind(𝟙)` act by twists `S_g` on `(Cᴳ)_A`. The tensor equivalence
`J : C ≌ (Cᴳ)_A` has natural isomorphisms `S_g ∘ J ≅ J ∘ T_g`. They
respect the coherent group law, the tensor product and the tensor unit.
The proof uses the given action and requires no division by `|G|`.

See EGNO, *Tensor Categories*, §§4.15 and 8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory CategoricalGroupAction MonoidalLeftAction
open Functor.LaxLeftLinear Functor.LeftLinear Functor.LaxMonoidal
open scoped MonoidalLeftAction CentralMonObj
set_option backward.isDefEq.respectTransparency false

namespace CategoricalGroupAction

variable {G C D : Type*} [Group G] [Category* C] [Category* D]
    [CategoricalGroupAction G C] [CategoricalGroupAction G D]

/-- The lineator of a module functor over `Discrete G` as a natural isomorphism
`S_g ∘ F ≅ F ∘ T_g`. The action coherence is carried by `F.LeftLinear`. -/
def lineatorIso (F : C ⥤ D) [F.LeftLinear (Discrete G)] (g : G) :
    F ⋙ act D g ≅ act C g ⋙ F :=
  NatIso.ofComponents (fun X => μₗIso F (Discrete.mk g) X)
    (fun f => μₗ_naturality_right F (Discrete.mk g) f)

end CategoricalGroupAction

namespace EquivariantObject

variable (G C : Type*) [Group G] [Finite G] [Category* C] [CategoricalGroupAction G C]
  [Abelian C] [MonoidalCategory C] [MonoidalGroupAction G C] [RigidCategory C]

local notation "I" => induction G C
local notation "A" => regularAlgebra G C
local notation "J" => CategoryTheory.Equivalence.functor (recovery G C)
local notation "R" => regularRightTranslation G C
local notation "D" => RightModules (Mon.X (A))

/-- The comparison maps make `J` a module functor over `Discrete G`. Its lineator
`S_g J X ≅ J(T_g X)` uses the shifts by `g` on the coinduced objects. -/
@[instance_reducible] def recoveryLeftLinear :
    letI := regularModuleAction G C
    (J).LeftLinear (Discrete G) := by
  letI := regularModuleAction G C
  letI : (J).LaxLeftLinear (Discrete G) := {
    μₗ g X := (recoveryShift C g.as X).hom
    μₗ_naturality_left := by
      rintro ⟨g⟩ ⟨h⟩ f X
      obtain rfl : g = h := Discrete.eq_of_hom f
      erw [Subsingleton.elim f (𝟙 _), id_actionHomLeft, id_actionHomLeft,
        CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    μₗ_naturality_right := fun g _ _ f => (recoveryActionIso C g.as).hom.naturality f
    μₗ_associativity := by
      rintro ⟨g⟩ ⟨h⟩ X
      apply Monad.Algebra.Hom.ext
      change inductionShift C (g*h) X ≫ ((J).map ((mulIso C g h).inv.app X)).f =
        𝟙 _ ≫ inductionShift C h X ≫ inductionShift C g ((act C h).obj X)
      rw [recovery_map, Category.id_comp, ← inductionShift_mul,
        Category.assoc, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
      erw [(I).map_id, Category.comp_id]
    μₗ_unitality := by
      intro X
      apply Monad.Algebra.Hom.ext
      change 𝟙 _ = inductionShift C (1 : G) X ≫ ((J).map ((oneIso G C).hom.app X)).f
      rw [recovery_map, inductionShift_one] }
  letI (g : Discrete G) (X : C) : IsIso (μₗ (J) g X) := (recoveryShift C g.as X).isIso_hom
  exact ModuleInternalHom.leftLinearOfIsIso (C := Discrete G) (J)

/-- The recovery equivalence with its coherent group action. -/
def recoveryEquivariant :
    letI := regularModuleAction G C
    ModuleEquivalence (Discrete G) C (D) := by
  letI := regularModuleAction G C
  exact { toFunctor := J, linear := recoveryLeftLinear G C }

/-- The action lineator agrees with the shift isomorphism on every object. -/
theorem recovery_lineator (g : G) :
    letI := regularModuleAction G C
    letI := recoveryLeftLinear G C
    lineatorIso (J) g = recoveryActionIso C g := by
  let := regularModuleAction G C
  let := recoveryLeftLinear G C
  apply Iso.ext
  apply NatTrans.ext
  rfl

variable [MonoidalPreadditive C]

/-- On carriers, the tensor unit comparison of `J` is the identity on `Ind(𝟙)`. -/
theorem recovery_unit : (ε (J)).f = 𝟙 (A).X := by
  change 𝟙 (A).X ≫ 𝟙 (A).X = _
  rw [Category.id_comp]

/-- The comparison on `J X ⊗_A J Y` pulls back along the quotient to
the adjoint tensorator `I X ⊗ I Y ⟶ I (X ⊗ Y)`. -/
@[reassoc] theorem quotient_recovery_tensorator (X Y : C) :
    CentralMonObj.tensorQuotient ((J).obj X) ((J).obj Y) ≫ (μ (J) X Y).f =
      inductionTensorator G C X Y := by
  let := inducedModulesMonoidal G C
  erw [show μ (J) X Y = (𝟙 ((J).obj X) ⊗ₘ 𝟙 ((J).obj Y)) ≫
        inducedModulesTensorator G C X Y ≫ 𝟙 ((J).obj (X ⊗ Y)) from
      Functor.Monoidal.transport_μ (inducedModulesIso G C) X Y,
    id_tensorHom_id, Category.id_comp, Category.comp_id]
  exact quotient_inducedModulesTensorator G C X Y

/-- The shifts intertwine the tensor products, including their unit comparisons. -/
theorem recoveryActionIso_monoidal (g : G) :
    letI := regularModuleAction G C
    letI := regularModuleMonoidalAction G C
    (recoveryActionIso C g).hom.IsMonoidal := by
  let := regularModuleAction G C
  let := regularModuleMonoidalAction G C
  constructor
  · apply Monad.Algebra.Hom.ext
    change (GaloisAlgebra.actHom (A) (R) g⁻¹ ≫ (ε (J)).f) ≫ inductionShift C g (𝟙_ C) =
      (ε (J)).f ≫ ((J).map (ε (act C g))).f
    erw [recovery_unit, Category.comp_id, Category.id_comp, recovery_map]
    apply (cancel_epi (GaloisAlgebra.actIso (A) (R) g).hom).mp
    change GaloisAlgebra.actHom (A) (R) g ≫ _ = regularTranslate C g ≫ _
    erw [← Category.assoc, GaloisAlgebra.actHom_comp, inv_mul_cancel, GaloisAlgebra.actHom_one,
      Category.id_comp, regularTranslate_eq, Category.assoc, ← Functor.map_comp,
      Functor.Monoidal.η_ε, CategoryTheory.Functor.map_id, Category.comp_id]
  · intro X Y
    apply Monad.Algebra.Hom.ext
    let P := (J).obj X
    let Q := (J).obj Y
    let S := GaloisAlgebra.twist (A) (R) g
    apply (cancel_epi (CentralMonObj.tensorQuotient (S.obj P) (S.obj Q))).mp
    change _ ≫ ((GaloisAlgebra.twistTensorIso (A) (R) g P Q).hom.f ≫ (μ (J) X Y).f) ≫
        inductionShift C g (X ⊗ Y) =
      _ ≫ ((recoveryShift C g X).hom ⊗ₘ (recoveryShift C g Y).hom).f ≫
        (μ (J) ((act C g).obj X) ((act C g).obj Y)).f ≫ ((J).map (μ (act C g) X Y)).f
    rw [Category.assoc, GaloisAlgebra.quotient_twistTensorIso_assoc,
      CentralMonObj.tensorQuotient_natural_assoc, recovery_map]
    erw [quotient_recovery_tensorator_assoc, quotient_recovery_tensorator_assoc,
      inductionShift_tensor]
    rfl

/-- Equivariance of the tensor equivalence `C ≌ (Cᴳ)_A`. Its group lineators
are monoidal natural isomorphisms for the action by right translations. -/
theorem recovery_equivariant_monoidal (g : G) :
    letI := regularModuleAction G C
    letI := regularModuleMonoidalAction G C
    letI := recoveryLeftLinear G C
    (lineatorIso (J) g).hom.IsMonoidal := by
  let := regularModuleAction G C
  let := regularModuleMonoidalAction G C
  let := recoveryLeftLinear G C
  rw [recovery_lineator]
  exact recoveryActionIso_monoidal G C g

/-- The recovery functor preserves sums of maps, since `I(f + p) = I(f) + I(p)`. -/
instance recovery_additive : (J).Additive where
  map_add {_ _ f p} := by
    apply Monad.Algebra.Hom.ext
    change ((J).map (f + p)).f = ((J).map f).f + ((J).map p).f
    rw [recovery_map, recovery_map, recovery_map, CategoryTheory.Functor.map_add]

variable (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]
  [∀ g : G, (act C g).Linear k]

/-- If every `T g` is `k`-linear, the canonical twists on `(Cᴳ)_A` are tensor functors. -/
@[instance_reducible] def regularModuleTensorAction :
    letI := regularModuleAction G C
    TensorGroupAction k G (D) :=
  GaloisAlgebra.tensorAction k (A) (R)

/-- Recovery is `k`-linear because it induces the maps `I(f)` on carriers. -/
instance recovery_linear : (J).Linear k where
  map_smul f r := by
    apply Monad.Algebra.Hom.ext
    change ((J).map (r • f)).f = r • ((J).map f).f
    rw [recovery_map, recovery_map, CategoryTheory.Functor.map_smul]

end EquivariantObject
end CatLib
