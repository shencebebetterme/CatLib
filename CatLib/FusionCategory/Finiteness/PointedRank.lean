/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:55:50 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.Braidings
public import CatLib.FusionCategory.Finiteness.Pointed
public import CatLib.TensorCategory.Ribbon.Pullback
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.TransferInstance

/-! # Rank-finiteness for pointed ribbon fusion categories

First enumerate the group laws on `n` labels and the classes in `H³(G,kˣ)`.
The corresponding `Vec_G^ω` form a finite list of actual fusion categories.
For each of these, enumerate all choices of braiding and ribbon twist.
Pullback along a tensor equivalence proves completeness of this list,
including the modular case. No choice of a positive twist is required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u v

/-- A group structure on a finite set is determined by its multiplication table. -/
theorem finite_groupLaws (I : Type*) [Finite I] : Finite (Group I) :=
  Finite.of_injective (fun g : Group I => letI := g; (HMul.hMul : I → I → I))
    (fun _ _ e => Group.ext e)

/-- Both the braiding and the compatible ribbon twist on the given tensor category. -/
abbrev RibbonChoices (C : Type*) [Category* C] [MonoidalCategory C] [RigidCategory C] :=
  Σ b : BraidedCategory C, letI := b; RibbonStructure C

theorem finite_ribbonChoices (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [FusionCategory k C] : Finite (RibbonChoices C) := by
  let := finite_braidings k C
  let : ∀ b : BraidedCategory C, letI := b; Finite (RibbonStructure C) :=
    fun _ => finite_ribbonStructures k C
  unfold RibbonChoices
  infer_instance

/-- Transport just the braiding to the source of a fully faithful tensor functor. -/
theorem exists_braidingChoice {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D)
    [F.Monoidal] [F.Full] [F.Faithful] :
    ∃ b : BraidedCategory C, letI := b; Nonempty F.Braided := by
  let b := BraidedCategory.ofFullyFaithful F
  let br : F.Braided := {
    braided X Y := by simp +instances [b,BraidedCategory.ofFullyFaithful,BraidedCategory.ofFaithful] }
  exact ⟨b,⟨br⟩⟩

/-- Pull the braiding and ribbon twist back along a linear tensor equivalence.
The same functor becomes braided and preserves all twist components. -/
theorem exists_ribbonChoices {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [RigidCategory C] [MonoidalCategory D] [RigidCategory D]
    [BraidedCategory D] (r : RibbonStructure D) (F : C ⥤ D)
    [F.Monoidal] [F.Full] [F.Faithful] :
    ∃ s : RibbonChoices C, letI := s.1
      Nonempty F.Braided ∧ ∀ X, F.map (s.2.θ.hom.app X) = r.θ.hom.app (F.obj X) := by
  obtain ⟨b,⟨br⟩⟩ := exists_braidingChoice F
  exact ⟨⟨b,r.pullback F⟩,⟨br⟩,r.map_pullback F⟩

namespace PointedRank
variable (k : Type u) [Field k] (n : ℕ)

/-- The multiplication table and a third cohomology class on that group. -/
abbrev Model :=
  Σ g : Group (ULift.{u} (Fin n)), letI := g
    groupCohomology (trivialAssociatorCoefficients (ULift.{u} (Fin n)) kˣ) 3

theorem finite_models [IsAlgClosed k] : Finite (Model k n) := by
  let := finite_groupLaws (ULift.{u} (Fin n))
  let : ∀ g : Group (ULift.{u} (Fin n)), letI := g
      Finite (groupCohomology (trivialAssociatorCoefficients (ULift.{u} (Fin n)) kˣ) 3) :=
    fun _ => finite_associator_cohomology _ k
  unfold Model
  infer_instance

variable {k n}

/-- The tensor category attached to a fixed-rank model. -/
abbrev space (a : Model k n) := letI := a.1; TwistedGradedVec.ofClass a.2

/-- A fixed rank gives a finite family of representatives up to tensor equivalence. -/
theorem exists_model [IsAlgClosed k] {C : Type v} [Category.{u} C] [PointedFusionCategory k C]
    (e : Fin n ≃ SimpleClass C) :
    ∃ (a : Model k n) (E : space a ≌ C), E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  let := FusionCategory.simpleUnit (C := C) k
  let f := (Equiv.ulift.{u}).trans (e.trans
    (simpleClassEquivTensorUnits (inferInstance : PointedTensorCategory k C).pointed))
  let g := f.group
  obtain ⟨ξ,E,lin,mon⟩ := PointedFusionCategory.exists_ofClass k (ULift.{u} (Fin n)) f.mulEquiv
  exact ⟨⟨g,ξ⟩,E,lin,mon⟩

variable (k n)

/-- Braiding and ribbon data on the graded tensor models of rank `n`. -/
abbrev RibbonModel := Σ a : Model k n, RibbonChoices (space a)

theorem finite_ribbonModels [IsAlgClosed k] : Finite (RibbonModel k n) := by
  let := finite_models k n
  let : ∀ a : Model k n, Finite (RibbonChoices (space a)) := fun _ => finite_ribbonChoices k _
  unfold RibbonModel
  infer_instance

/-- A finite list covers every pointed ribbon fusion category of rank `n`,
including all pointed modular categories, up to linear braided equivalence
preserving the twist. -/
theorem finite_pointed_ribbon_of_rank [IsAlgClosed k] :
    ∃ s : Finset (RibbonModel k n),
      ∀ (C : Type v) [Category.{u} C] [PointedFusionCategory k C] [BraidedCategory C],
      (Fin n ≃ SimpleClass C) → ∀ r : RibbonStructure C, ∃ a ∈ s, letI := a.2.1
        ∃ E : space a.1 ≌ C, E.functor.Linear k ∧ Nonempty E.functor.Braided ∧
          ∀ X, E.functor.map (a.2.2.θ.hom.app X) = r.θ.hom.app (E.functor.obj X) := by
  let := finite_ribbonModels k n
  let := Fintype.ofFinite (RibbonModel k n)
  refine ⟨Finset.univ,?_⟩
  intro C _ _ _ e r
  obtain ⟨a,E,lin,⟨mon⟩⟩ := exists_model (k := k) e
  obtain ⟨b,br,tw⟩ := exists_ribbonChoices r E.functor
  exact ⟨⟨a,b⟩,Finset.mem_univ _,E,lin,br,tw⟩

end PointedRank
end CatLib
