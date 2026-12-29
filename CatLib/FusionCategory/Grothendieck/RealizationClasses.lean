/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:30:46 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.TableRealization
public import CatLib.FusionCategory.Finiteness.TensorClasses
public import CatLib.FusionCategory.Finiteness.BraidedClasses
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-!
# Tensor, braided and ribbon classes of realizations of a fusion table

Each realization records its based-ring identification. Equivalence of
realizations forgets the numbering of simple objects. All three relations
are instances of the corresponding family relations used in finiteness
theorems, with the same interpretation via exact linear functors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u v w

/-- On a family of linear tensor categories the two definitions agree.
Additivity of an equivalence follows from preservation of binary products. -/
theorem tensorFamilySetoid_iff (k : Type w) [Field k] {J : Type*} (C : J → Type u)
    [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
    [∀ i, MonoidalCategory (C i)] [∀ i, Limits.HasBinaryBiproducts (C i)] (i j : J) :
    (tensorFamilySetoid k C).r i j ↔ TensorCategory.IsTensorEquivalent k (C i) (C j) := by
  rw [TensorCategory.isTensorEquivalent_iff]
  constructor
  · rintro ⟨E,l,⟨m⟩⟩
    exact ⟨E,m,Functor.additive_of_preserves_binary_products _,l⟩
  · rintro ⟨E,m,_,l⟩
    exact ⟨E,l,⟨m⟩⟩

namespace FusionTable

/-- A realization with a specified braiding. -/
structure BraidedRealization (k : Type w) [Field k] {n : ℕ}
    {t : FusionTable n} {unit dual} (h : t.Laws unit dual) extends Realization.{u,v,w} k h where
  [braiding : BraidedCategory C]

attribute [instance] BraidedRealization.braiding

/-- A braided realization with a specified ribbon structure. -/
structure RibbonRealization (k : Type w) [Field k] {n : ℕ}
    {t : FusionTable n} {unit dual} (h : t.Laws unit dual) extends BraidedRealization.{u,v,w} k h where
  ribbon : RibbonStructure C

variable (k : Type w) [Field k] {n : ℕ} {t : FusionTable n} {unit dual} (h : t.Laws unit dual)

section Construction
variable [IsAlgClosed k] (C : Type u) [Category.{v} C] [FusionCategory k C] [BraidedCategory C]
    (e : Fin n ≃ SimpleClass C) (ht : categoryTable k e = t)

/-- Use the given simple representatives as the numbering. -/
def BraidedRealization.ofTable : BraidedRealization k h :=
  BraidedRealization.mk (Realization.ofTable k h C e ht) (braiding := inferInstanceAs (BraidedCategory C))

/-- Bundle a ribbon category with the given identification of its fusion rules. -/
def RibbonRealization.ofTable (r : RibbonStructure C) : RibbonRealization k h :=
  RibbonRealization.mk (BraidedRealization.ofTable k h C e ht) r

end Construction

/-- Equivalence of the underlying linear tensor categories. -/
def Realization.tensorSetoid : Setoid (Realization.{u,v,w} k h) :=
  tensorFamilySetoid k (fun P => P.C)

/-- Equivalence preserving the braiding. -/
def BraidedRealization.braidedSetoid : Setoid (BraidedRealization.{u,v,w} k h) :=
  LinearBraidedEquivalence.familySetoid k (fun P => P.C)

/-- Equivalence preserving both braiding and twist. -/
def RibbonRealization.ribbonSetoid : Setoid (RibbonRealization.{u,v,w} k h) :=
  RibbonStructure.familySetoid k (C := fun P => P.C) ribbon

variable {k h}

/-- The chosen bijection from numbered labels to simple classes. -/
abbrev Realization.labels (P : Realization k h) : Fin n ≃ SimpleClass P.C :=
  P.identification.indices

/-- Read the table directly from the realization without a separate enumeration. -/
theorem Realization.table_eq [IsAlgClosed k] (P : Realization k h) :
    categoryTable k P.labels = t :=
  letI := Fintype.ofEquiv _ P.labels
  P.categoryTable_indices

theorem Realization.tensorSetoid_iff (P Q : Realization.{u,v,w} k h) :
    (tensorSetoid k h).r P Q ↔ TensorCategory.IsTensorEquivalent k P.C Q.C :=
  tensorFamilySetoid_iff k (fun P : Realization k h => P.C) P Q

theorem BraidedRealization.braidedSetoid_iff (P Q : BraidedRealization.{u,v,w} k h) :
    (braidedSetoid k h).r P Q ↔ TensorCategory.IsBraidedEquivalent k P.C Q.C :=
  (TensorCategory.isBraidedEquivalent_iff_nonempty k P.C Q.C).symm

theorem RibbonRealization.ribbonSetoid_iff (P Q : RibbonRealization.{u,v,w} k h) :
    (ribbonSetoid k h).r P Q ↔ TensorCategory.IsRibbonEquivalent k P.ribbon.θ Q.ribbon.θ :=
  RibbonStructure.equivalentOver_iff_isRibbonEquivalent k P.ribbon Q.ribbon

end FusionTable
end CatLib
