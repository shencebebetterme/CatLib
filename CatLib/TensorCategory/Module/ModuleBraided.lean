module

public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.Hopf_
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Simple

/-! # Module actions and double braiding

These definitions use the existing actions, linear functors, duals and center of a
monoidal category. The exactness and centralization predicates are meaningful for
categories more general than the finite tensor categories in Chapters 7 and 8.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace CatLib

section ModuleActions

variable (C : Type*) [Category* C] [MonoidalCategory C]
variable {M N : Type*} [Category* M] [Category* N] [MonoidalLeftAction C M]
  [MonoidalLeftAction C N]

open MonoidalLeftAction

/-- A full subcategory on objects satisfying `S` is a module subcategory when
acting on any of its objects `m` by any `X : C` gives another such object. -/
def IsModuleSubcategory (S : ObjectProperty M) : Prop :=
  ∀ (X : C) (m : M), S m → S (X ⊙ₗ m)

/-- A natural transformation `a` between module functors `F` and `G` respects
the action if its component at `X ⊙ₗ m` intertwines their two lineators. -/
def IsModuleNatTrans {F G : M ⥤ N} [F.LeftLinear C] [G.LeftLinear C] (a : F ⟶ G) : Prop :=
  ∀ (X : C) (m : M), Functor.LaxLeftLinear.μₗ F X m ≫ a.app (X ⊙ₗ m) =
    X ⊴ₗ a.app m ≫ Functor.LaxLeftLinear.μₗ G X m

/-- The left action of `C` on `M` satisfies the exactness condition (7.5.1)
if each projective object `P` of `C` sends every object of `M` to a projective. -/
def IsExactModuleAction (M : Type*) [Category* M] [MonoidalLeftAction C M] : Prop :=
  ∀ (P : C), Projective P → ∀ m : M, Projective (P ⊙ₗ m)

/-- If the unit of `C` is projective, exactness of its action on `M` is equivalent
to projectivity of every object of `M` (the argument in Example 7.5.4). -/
theorem isExactModuleAction_iff_of_projective_unit [h : Projective (𝟙_ C)] :
    IsExactModuleAction C M ↔ ∀ m : M, Projective m := by
  constructor
  · intro hM m
    exact Projective.of_iso (λₗ[C] m) (hM _ h m)
  · intro hM _ _ m
    exact hM _

/-- An internal Hom from `m` to `n` represents the presheaf sending `X : C`
to maps `X ⊙ₗ m ⟶ n`. The witness on `H` includes naturality in `X`. -/
abbrev ModuleInternalHom (m n : M) (H : C) :=
  ((MonoidalLeftAction.actionRight C m).op ⋙ yoneda.obj n).RepresentableBy H

/-- For an internal Hom represented by `H`, evaluation acts on `m` and lands
in `n`. It corresponds to the identity of `H` under the representing bijection. -/
def ModuleInternalHom.eval {m n : M} {H : C} (h : ModuleInternalHom C m n H) :
    H ⊙ₗ m ⟶ n := h.homEquiv (𝟙 H)

end ModuleActions

section AlgebraObjects

open CategoryTheory.Limits MonObj

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A right action of an algebra object `A` on `M`, using the unit and
associator of `C` to state the two module laws. -/
structure RightModuleObject (A : C) [MonObj A] (M : C) where
  /-- The action consumes an algebra element on the right. -/
  act : M ⊗ A ⟶ M
  /-- Acting by the unit agrees with the right unitor. -/
  unit : M ◁ η[A] ≫ act = (ρ_ M).hom
  /-- Multiplication in `A` agrees with iterating the right action. -/
  assoc : M ◁ μ[A] ≫ act = (α_ M A A).inv ≫ act ▷ A ≫ act

/-- Tensor a right module `r` on `M` and a left module on `N` over the same
algebra `A` by coequalizing the two actions on `(M ⊗ A) ⊗ N`. -/
noncomputable def relativeTensor {A M N : C} [MonObj A] (r : RightModuleObject A M)
    [ModObj A N] [HasCoequalizers C] : C :=
  coequalizer (r.act ▷ N) ((α_ M A N).hom ≫ M ◁ ModObj.smul (M := A) (X := N))

/-- The map `s : A ⟶ A ⊗ A` preserves both regular actions of the algebra `A`.
Multiplication acts on the outer factors of `A ⊗ A`. -/
def IsBimoduleComultiplication {A : C} [MonObj A] (s : A ⟶ A ⊗ A) : Prop :=
  μ[A] ≫ s = A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A ∧
  μ[A] ≫ s = s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]

/-- An internal algebra `A` is separable if its multiplication has an
`A`-bimodule section. -/
def IsSeparableAlgebraObject (A : C) [MonObj A] : Prop :=
  ∃ s : A ⟶ A ⊗ A, IsBimoduleComultiplication s ∧ s ≫ μ[A] = 𝟙 A

/-- A coalgebra structure on the algebra object `A` is Frobenius if its
comultiplication is a bimodule map. -/
def IsFrobeniusAlgebraObject (A : C) [MonObj A] [ComonObj A] : Prop :=
  IsBimoduleComultiplication (ComonObj.comul (X := A))

end AlgebraObjects

section PreMetric

variable {k G : Type*} [Field k] [CommGroup G]

/-- The polarization of a units-valued function `q` is the ratio of its value
on the product to its values on the two factors. -/
def polarization (q : G → kˣ) (g h : G) : kˣ := q (g * h) / (q g * q h)

/-- A pre-metric structure on a finite abelian group `G` with values in `kˣ`
is an inversion-invariant quadratic function with bicharacter polarization. -/
structure PreMetricForm (k G : Type*) [Field k] [CommGroup G] [Finite G] where
  /-- The quadratic function on the given group. -/
  q : G → kˣ
  /-- Inversion fixes the quadratic function. -/
  inv (g : G) : q g⁻¹ = q g
  /-- The symmetric polarization is multiplicative in its first variable. -/
  polar_mul (g h t : G) :
    polarization q (g * h) t = polarization q g t * polarization q h t

variable [Finite G]

/-- The radical of the bicharacter of `Q` is trivial precisely when `Q`
makes `G` a metric group. -/
def PreMetricForm.IsMetric (Q : PreMetricForm k G) : Prop :=
  ∀ g : G, (∀ h : G, polarization Q.q g h = 1) → g = 1

/-- The S-matrix of the pointed pre-modular category determined by `Q`
has bicharacter values as its entries (Example 8.13.5). -/
def PreMetricForm.pointedS (Q : PreMetricForm k G) (g h : G) : k :=
  (polarization Q.q g h : kˣ)

/-- Interchanging the two simple labels of a pointed category preserves the
S-entry because the underlying group and the scalar group commute. -/
theorem PreMetricForm.pointedS_comm (Q : PreMetricForm k G) (g h : G) :
    Q.pointedS g h = Q.pointedS h g := by
  simp only [PreMetricForm.pointedS, polarization, mul_comm g h, mul_comm (Q.q g) (Q.q h)]

end PreMetric

section Braiding

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding on `X ⊗ Y` first moves `X` past `Y` and then back. -/
def doubleBraiding (X Y : C) : X ⊗ Y ≅ X ⊗ Y := β_ X Y ≪≫ β_ Y X

/-- Objects `X` and `Y` centralize each other when their double braiding is the identity. -/
def Centralizes (X Y : C) : Prop := (doubleBraiding X Y).hom = 𝟙 (X ⊗ Y)

/-- Centralization is symmetric in the objects `X` and `Y`. -/
theorem Centralizes.symm {X Y : C} (h : Centralizes X Y) : Centralizes Y X := by
  change (β_ Y X).hom ≫ (β_ X Y).hom = 𝟙 _
  change (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ at h
  apply (cancel_epi (β_ X Y).hom).mp
  simp [← Category.assoc, h]

/-- The centralizer of the full subcategory on `D` consists of the objects `X`
whose double braiding with each `Y` in `D` is trivial. -/
def braidedCentralizer (D : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∀ Y, D Y → Centralizes X Y

/-- Two full subcategories `A` and `B` centralize each other exactly when either
lies in the centralizer of the other. -/
theorem le_braidedCentralizer_iff (A B : ObjectProperty C) :
    A ≤ braidedCentralizer B ↔ B ≤ braidedCentralizer A :=
  ⟨fun h Y hY X hX ↦ (h X hX Y hY).symm, fun h X hX Y hY ↦ (h Y hY X hX).symm⟩

/-- In a symmetric category the double braiding of every pair of objects is trivial. -/
theorem centralizes_of_symmetric {D : Type*} [Category* D] [MonoidalCategory D]
    [SymmetricCategory D] (X Y : D) : Centralizes X Y :=
  SymmetricCategory.symmetry X Y

/-- A twist on `C` is a natural automorphism of the identity whose value on a
tensor product is determined by its values on the factors and their double braiding. -/
structure BraidingTwist (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] where
  /-- The natural automorphism with components θ_X. -/
  θ : 𝟭 C ≅ 𝟭 C
  /-- The balancing identity (8.32). -/
  tensor (X Y : C) : θ.hom.app (X ⊗ Y) =
    (doubleBraiding X Y).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y)

/-- A twist `t` is ribbon when the component on the book's left dual agrees with
the mate of the component on `X`. Mathlib calls this dual `Xᘁ`. -/
def BraidingTwist.IsRibbon [RigidCategory C] (t : BraidingTwist C) : Prop :=
  ∀ X : C, rightAdjointMate (t.θ.hom.app X) = t.θ.hom.app (Xᘁ)

/-- The canonical monoidal functor from a braided category `C` to its center
preserves the braiding on the nose after the tensor constraints (8.6.1). -/
noncomputable instance centerOfBraided_preservesBraiding : (Center.ofBraided C).Braided where
  braided X Y := by
    apply Center.ext
    change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 _
    simp

/-- On the canonical lift of a braided category into its center, every
central morphism is determined by its underlying map. -/
def centerOfBraidedFullyFaithful : (Center.ofBraided C).FullyFaithful where
  preimage f := f.f

/-- A central structure on a monoidal functor `F : C ⥤ D` consists of a braided
lift to the Drinfeld center of `D` and a monoidal comparison with `F`. -/
structure CentralStructure {D : Type*} [Category* D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] where
  /-- The chosen lift of `F` to the center. -/
  lift : C ⥤ Center D
  /-- The lift preserves the tensor and braiding. -/
  [braided : lift.Braided]
  /-- Forgetting the half-braiding recovers `F` up to natural isomorphism. -/
  compare : lift ⋙ Center.forget D ≅ F
  /-- The comparison respects the tensor constraints. -/
  [monoidal : NatTrans.IsMonoidal compare.hom]

attribute [instance] CentralStructure.braided CentralStructure.monoidal

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]

/-- For two simple objects, projective centralization asks that their double
braiding act as a nonzero scalar. This formula also makes sense for any `X,Y`. -/
def HasScalarDoubleBraiding (X Y : C) : Prop :=
  ∃ t : kˣ, (doubleBraiding X Y).hom = (t : k) • 𝟙 (X ⊗ Y)

/-- In a fusion category, `X` and `Y` projectively centralize one another if
every pair of their simple constituents has scalar double braiding. A simple
constituent is detected by a monomorphism into the given semisimple object. -/
def ProjectivelyCentralizes (X Y : C) : Prop :=
  ∀ (S T : C) [Simple S] [Simple T] (i : S ⟶ X) (j : T ⟶ Y),
    Mono i → Mono j → HasScalarDoubleBraiding k S T

/-- The projective centralizer of the full subcategory on `D` consists of objects
projectively centralizing each of its members, constituent by constituent. -/
def projectiveCentralizer (D : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∀ Y, D Y → ProjectivelyCentralizes k X Y

end Braiding

end CatLib
