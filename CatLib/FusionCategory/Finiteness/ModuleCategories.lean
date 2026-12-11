module

public import CatLib.FusionCategory.Finiteness.ModuleActionModels
public import CatLib.FusionCategory.Finiteness.ModuleTables
public import CatLib.FusionCategory.Finiteness.TensorFunctors
public import CatLib.Classification.FiniteRepresentatives

/-! # Finiteness of indecomposable semisimple module categories

Fix a fusion category `C` over an algebraically closed field `k` of
characteristic zero. The positive based action of `K₀(C)` bounds both
the number of simple objects of `M` and the action coefficients.
On each table, transporting the action to a common graded category
gives a single underlying linear functor up to isomorphism. Rigidity
of tensor functors then gives finitely many module equivalence classes.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

namespace ModuleEquivalence
variable (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
  {N P : Type*} [Category* N] [Category* P] [MonoidalLeftAction C N] [MonoidalLeftAction C P]

/-- The identity equivalence of `M` has identity action comparisons. -/
def refl : ModuleEquivalence C M M where
  toModuleFunctor := ModuleFunctor.id C M
  isEquivalence := inferInstanceAs (𝟭 M).IsEquivalence

variable {C M}

/-- Composition of module equivalences, with the composite lineator
`X ⊙ G(Fm) ≅ G(X ⊙ Fm) ≅ G(F(X ⊙ m))`. -/
def trans (F : ModuleEquivalence C M N) (G : ModuleEquivalence C N P) :
    ModuleEquivalence C M P where
  toModuleFunctor := F.toModuleFunctor.comp G.toModuleFunctor
  isEquivalence := inferInstanceAs (F.toFunctor ⋙ G.toFunctor).IsEquivalence

end ModuleEquivalence

universe v u
variable (k : Type u) [Field k] (C : Type*) [Category* C] [FusionCategory k C]

/-- A nonzero indecomposable semisimple `C`-module category. The simple
classes and the action coefficients are intrinsic, with no labels chosen. -/
structure SemisimpleModuleModel where
  /-- The objects of `M`. -/
  carrier : Type v
  /-- The Hom spaces of `M` are in the universe of `k`. -/
  [category : Category.{u} carrier]
  /-- Kernels and cokernels in `M`. -/
  [abelian : Abelian carrier]
  /-- Scalar multiplication by `k` on morphisms. -/
  [linear : Linear k carrier]
  /-- The action with its associativity and unit comparisons. -/
  [action : MonoidalLeftAction C carrier]
  /-- The action is linear in both variables and exact in `C`. -/
  [moduleCategory : LinearModuleCategory C carrier k]
  /-- Every object of `M` is a finite direct sum of simples. -/
  semisimple : ∀ m : carrier, IsFiniteSemisimple m
  /-- The zero category is excluded. -/
  nonzero : Nonempty (SimpleClass carrier)
  /-- No proper nonempty subset of simples is stable under `C`. -/
  indecomposable : IsIndecomposableSemisimpleAction (C := C) (M := carrier)

namespace SemisimpleModuleModel

attribute [instance] category abelian linear action moduleCategory

/-- Equivalence of module categories. The underlying functor automatically
respects the `k`-action by `ModuleFunctor.linearOfAction`. -/
def moduleSetoid : Setoid (SemisimpleModuleModel.{v} k C) where
  r X Y := Nonempty (ModuleEquivalence C X.carrier Y.carrier)
  iseqv :=
    { refl := fun X => ⟨ModuleEquivalence.refl C X.carrier⟩
      symm := fun ⟨F⟩ => ⟨F.inverse⟩
      trans := fun ⟨F⟩ ⟨G⟩ => ⟨F.trans G⟩ }

variable [IsAlgClosed k]
  {J : Type*} {M : J → Type v}
  [∀ j, Category.{u} (M j)] [∀ j, Abelian (M j)] [∀ j, Linear k (M j)]
  [∀ j, MonoidalLeftAction C (M j)] [∀ j, LinearModuleCategory C (M j) k]
  (ss : ∀ j (m : M j), IsFiniteSemisimple m)

open LinearAction

/-- Any family with a fixed action table lies over at most one isomorphism
class of underlying linear functors `C ⥤ Rexₖ(Vec_I,Vec_I)`. -/
theorem single_model_of_table {I : Type u} [Finite I] (l : ∀ j, I ≃ SimpleClass (M j))
    (d : SimpleClass C → I → I → ℕ)
    (h : ∀ j (i : SimpleClass C) a b,
      Module.finrank k (((l j) b).rep ⟶ i.rep ⊙ₗ ((l j) a).rep) = d i a b) :
    ∃ s : Finset J, s.card ≤ 1 ∧ ∀ j, ∃ t ∈ s,
      Nonempty (model k C (l j) (ss j) ≅ model k C (l t) (ss t)) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl e => exact ⟨∅, by simp, fun j => isEmptyElim j⟩
  | inr e =>
    obtain ⟨r⟩ := e
    refine ⟨{r}, by simp, fun j => ⟨r, by simp, ⟨?_⟩⟩⟩
    exact modelIso k (l j) (ss j) (l r) (ss r) fun i a b => (h j i a b).trans (h r i a b).symm

variable [CharZero k]

include ss in
/-- For a prescribed table, the remaining choices are the monoidal
structures on one underlying functor. Representatives are drawn from
the original family of module categories. -/
theorem finite_family_of_table {I : Type u} [Finite I] (l : ∀ j, I ≃ SimpleClass (M j))
    (d : SimpleClass C → I → I → ℕ)
    (h : ∀ j (i : SimpleClass C) a b,
      Module.finrank k (((l j) b).rep ⟶ i.rep ⊙ₗ ((l j) a).rep) = d i a b) :
    ∃ s : Finset J, ∀ j, ∃ t ∈ s, Nonempty (ModuleEquivalence C (M t) (M j)) := by
  let P := GradedVec k I
  let D := (endofunctors k P).FullSubcategory
  let T : J → C ⥤ D := fun j => model k C (l j) (ss j)
  let (A B : D) : Module.Finite k (A ⟶ B) :=
    LinearAction.finiteDimensional k (split_of_isAlgClosed P k) (GradedVec.semisimple k) A B
  obtain ⟨s, _, hs⟩ := single_model_of_table k C ss l d h
  obtain ⟨r, hr⟩ := finite_tensorFunctors_of_finite_underlying k T ⟨s, hs⟩
  refine ⟨r, fun j => ?_⟩
  obtain ⟨t, ht, e, he⟩ := hr j
  exact ⟨t, ht, ⟨(moduleEquivalenceOfModelIso k (l j) (ss j) (l t) (ss t) e).inverse⟩⟩

include ss in
/-- Every family of indecomposable semisimple `C`-module categories admits
a finite subfamily containing a representative of each module equivalence
class. Neither the ranks nor the simple action multiplicities are inputs. -/
theorem finite_family (irr : ∀ j, IsIndecomposableSemisimpleAction (C := C) (M := M j)) :
    ∃ s : Finset J, ∀ j, ∃ t ∈ s, Nonempty (ModuleEquivalence C (M t) (M j)) := by
  classical
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  let B := (fusionBasedRingData (C := C) k).toPositiveBasis
  let := PositiveModuleBasis.finite_action_tables B
  have bound (j : J) : ∃ A : PositiveModuleBasis.BoundedActionTable B,
      ∃ l : SimpleClass (M j) ≃ Fin A.1.val, ∀ (i : SimpleClass C) s t,
        Module.finrank k (t.rep ⟶ i.rep ⊙ₗ s.rep) = (A.2 i (l t) (l s)).val :=
    Categorification.exists_bounded_module_table k (fusionCategorification (C := C) k) (irr j) (ss j)
  choose T hT using bound
  refine finite_representatives_of_finite_range T (Set.toFinite _)
    (fun t j => Nonempty (ModuleEquivalence C (M t) (M j))) ?_
  intro A _
  let K := { j : J // T j = A }
  have fiber (j : K) : ∃ l : SimpleClass (M j.val) ≃ Fin A.1.val, ∀ (i : SimpleClass C) s t,
      Module.finrank k (t.rep ⟶ i.rep ⊙ₗ s.rep) = (A.2 i (l t) (l s)).val := by
    obtain ⟨x, hx⟩ := j
    subst A
    exact hT x
  choose l hl using fiber
  refine finite_family_of_table k C (M := fun j : K => M j.val) (fun j => ss j.val)
    (fun j => (Equiv.ulift.{u}).trans (l j).symm) (fun i a b => (A.2 i b.down a.down).val) ?_
  intro j i a b
  rw [hl]
  simp

/-- The quotient by genuine `C`-module equivalences of all nonzero
indecomposable semisimple module categories is finite. -/
theorem finite_classes : Finite (Quotient (moduleSetoid.{v} k C)) := by
  obtain ⟨s, hs⟩ := finite_family k C (M := fun X : SemisimpleModuleModel.{v} k C => X.carrier)
    (fun X => X.semisimple) (fun X => X.indecomposable)
  exact finite_quotient_of_representatives _ s hs

end SemisimpleModuleModel
end CatLib
