/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:13:33 +08:00
-/
module

public import CatLib.Modular.ActionClasses
public import CatLib.TensorCategory.Extension.ActionClasses

/-! # Coherent lifting of a modular-data action

A lift acts on the category itself. The multiplication and unit comparisons
are required to be coherent. A homomorphism of isomorphism classes alone
does not assert this. The final obstruction belongs to degree three for
the coefficient action of a *chosen* homomorphism of classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDataEquiv

open CategoryTheory CategoricalGroupAction BraidedAutEquivClass
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
universe u v

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [BraidedFusionCategory k C]
    {r : RibbonStructure C}

section
variable {G : Type*} [Group G] (ρ : G →* ModularDataEquiv k r r)

/-- Realization by a coherent braided tensor action inducing exactly the
specified permutations. The equality of twists follows from the labels. -/
def ActionLifts : Prop :=
  ∃ (_ : CategoricalGroupAction G C) (_ : TensorGroupAction k G C)
      (_ : IsBraidedGroupAction G C),
    ∀ g : G, SimpleClass.equivOfEquivalence (equivalence C g) = (ρ g).labels

variable {ρ}

/-- The unmarked braided class homomorphism of a lift. -/
def braidedClasses (τ : ClassLift ρ) : G →* BraidedAutEquivClass k C :=
  (r.autoSubgroup k).subtype.comp τ.val

theorem braidedClasses_labels (τ : ClassLift ρ) (g : G) :
    (braidedClasses τ g).simplePerm = (ρ g).labels :=
  Equiv.ext fun i => (r.autoToData_labels (τ.val g) i).symm.trans
    (congrArg (fun e => e.labels i) (DFunLike.congr_fun τ.property g))

/-- Every representative of a lifted class preserves the ribbon twist. -/
theorem preservesTwist_of_classLift (τ : ClassLift ρ) (g : G)
    (F : LinearBraidedEquivalence k C C) (h : of F = braidedClasses τ g) :
    TensorCategory.PreservesTwist F.equiv.functor r.θ r.θ :=
  (ρ g).preservesTwist_of_labels F
    ((congrArg simplePerm h).trans (braidedClasses_labels τ g))

/-- All coherent lifts of a label action, keeping both the class
homomorphism and the actual action functors. -/
abbrev CoherentLift (ρ : G →* ModularDataEquiv k r r) :=
  Σ τ : ClassLift ρ, Lift (braidedClasses τ)

/-- An action on the given category supplies its own class homomorphism. -/
def coherentLiftOfAction [CategoricalGroupAction G C] [TensorGroupAction k G C]
    [IsBraidedGroupAction G C]
    (lab : ∀ g : G, SimpleClass.equivOfEquivalence (equivalence C g) = (ρ g).labels) :
    CoherentLift ρ := by
  letI (g : G) : (act C g).Additive :=
    (equivalence C g).functor.additive_of_preserves_binary_products
  let f := braidedClassHom k G C
  let a : G →* r.autoSubgroup k := f.codRestrict _ fun g =>
    r.mem_autoSubgroup_of_data (ρ g) _ (lab g)
  have h : (r.autoToData k).comp a = ρ :=
    DFunLike.ext _ _ fun g => ModularDataEquiv.ext (Equiv.ext fun i =>
      (r.autoToData_labels (a g) i).trans (Equiv.ext_iff.mp (lab g) i))
  exact ⟨⟨a,h⟩,braidedLift k G C⟩

theorem actionLifts_iff_coherentLift :
    ActionLifts ρ ↔ Nonempty (CoherentLift ρ) := by
  constructor
  · rintro ⟨actn,tens,br,lab⟩
    exact ⟨coherentLiftOfAction lab⟩
  · rintro ⟨τ,L⟩
    exact ⟨L.action,L.tensor,L.braided,fun g =>
      (congrArg simplePerm (L.represents g)).trans (braidedClasses_labels τ g)⟩

theorem actionLifts_iff_classLift :
    ActionLifts ρ ↔ ∃ τ : ClassLift ρ, Nonempty (Lift (braidedClasses τ)) := by
  rw [actionLifts_iff_coherentLift]
  exact ⟨fun ⟨τ,L⟩ => ⟨τ,⟨L⟩⟩, fun ⟨τ,⟨L⟩⟩ => ⟨τ,L⟩⟩

theorem ActionLifts.pointwise (h : ActionLifts ρ) : Pointwise ρ :=
  pointwise_of_classLift (actionLifts_iff_classLift.mp h).choose

end

variable {G : Type (max u v)} [Group G] {ρ : G →* ModularDataEquiv k r r}

/-- A class lift together with vanishing of its third obstruction is
necessary and sufficient. The obstruction is tested for the same lift. -/
theorem actionLifts_iff_obstruction₃ :
    ActionLifts ρ ↔ ∃ τ : ClassLift ρ, obstruction₃ (braidedClasses τ) = 0 :=
  actionLifts_iff_classLift.trans (exists_congr fun _ => (obstruction₃_eq_zero_iff_lift _).symm)

/-- A criterion without a class lift as input. First test the label
permutations by polynomial equations. Then test the splittings of the
pullback extension for the degree-three obstruction. -/
theorem actionLifts_iff_splitting :
    ActionLifts ρ ↔ ∃ (h : Pointwise ρ) (s : (actionExtension h).Splitting),
      obstruction₃ (braidedClasses (actionSplittingEquiv h s)) = 0 := by
  rw [actionLifts_iff_obstruction₃]
  constructor
  · rintro ⟨τ,hτ⟩
    let h := pointwise_of_classLift τ
    exact ⟨h,(actionSplittingEquiv h).symm τ,by rwa [Equiv.apply_symm_apply]⟩
  · rintro ⟨h,s,z⟩
    exact ⟨_,z⟩

/-- Equivalently, fix arbitrary individual lifts and solve the kernel
correction equation. This form works even for a nonabelian kernel. -/
theorem actionLifts_iff_corrections (s : HomLift.Choices (r.autoToData k) ρ) :
    ActionLifts ρ ↔ ∃ b : HomLift.Corrections s,
      obstruction₃ (braidedClasses (correctionEquiv s b)) = 0 := by
  rw [actionLifts_iff_obstruction₃]
  exact (correctionEquiv s).exists_congr_right.symm

end CatLib.ModularDataEquiv
