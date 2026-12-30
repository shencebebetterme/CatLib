/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:55:38 +08:00
-/
module

public import CatLib.Modular.ActionLift
public import CatLib.TensorCategory.Extension.LiftClasses

/-! # Isomorphism classes of coherent actions with prescribed labels

An isomorphism acts on each component by a monoidal natural isomorphism
and satisfies the multiplication square. This fixes the class of each
component. No further quotient by conjugating the ambient category is
taken.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDataEquiv
open CategoryTheory BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
universe u v

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [BraidedFusionCategory k C]
    {r : RibbonStructure C} {G : Type (max u v)} [Group G]

/-- Isomorphism classes of all coherent lifts of the label action. -/
abbrev CoherentClasses (ρ : G →* ModularDataEquiv k r r) :=
  Σ τ : ClassLift ρ, LiftClasses (braidedClasses τ)

variable {ρ : G →* ModularDataEquiv k r r}

/-- Forget the choice of action functors up to isomorphism of actions. -/
def classOfAction (x : CoherentLift ρ) : CoherentClasses ρ :=
  ⟨x.1, Quotient.mk _ x.2⟩

theorem classOfAction_surjective :
    Function.Surjective (classOfAction (ρ := ρ)) := by
  rintro ⟨τ,q⟩
  obtain ⟨L,rfl⟩ := Quotient.exists_rep q
  exact ⟨⟨τ,L⟩,rfl⟩

theorem actionLifts_iff_coherentClasses :
    ActionLifts ρ ↔ Nonempty (CoherentClasses ρ) :=
  actionLifts_iff_coherentLift.trans
    ⟨Nonempty.map classOfAction, Nonempty.map (Function.surjInv classOfAction_surjective)⟩

/-- The disjoint union above identifies precisely the actual actions
intertwined by monoidal natural isomorphisms. The unit square follows
from the displayed multiplication squares. -/
theorem classOfAction_eq_iff (x y : CoherentLift ρ) :
    classOfAction x = classOfAction y ↔
      ∃ a : ∀ g, x.2.representatives.F g ≅ y.2.representatives.F g,
        (∀ g, (a g).hom.IsMonoidal) ∧
        ∀ g h X, (x.2.comparisons.iso g h).hom.app X ≫ (a (g*h)).hom.app X =
          (a g).hom.app ((x.2.representatives.F h).obj X) ≫
          (y.2.representatives.F g).map ((a h).hom.app X) ≫
          (y.2.comparisons.iso g h).hom.app X := by
  obtain ⟨τ,L⟩ := x
  obtain ⟨σ,M⟩ := y
  constructor
  · intro h
    have e : τ = σ := congrArg Sigma.fst h
    subst σ
    have eq : Quotient.mk (Lift.isomorphism _) L = Quotient.mk _ M :=
      eq_of_heq (Sigma.mk.inj h).2
    obtain ⟨a,ha⟩ : L.Isomorphic M := Quotient.exact eq
    exact ⟨a.iso,a.monoidal,ha⟩
  · rintro ⟨a,mon,sq⟩
    have e : τ = σ := by
      apply Subtype.ext
      apply MonoidHom.ext
      intro g
      apply Subtype.ext
      change braidedClasses τ g = braidedClasses σ g
      rw [← L.representatives.represents g, ← M.representatives.represents g]
      exact of_eq_iff.mpr ⟨a g, mon g⟩
    subst σ
    have hm : L.Isomorphic M := ⟨{iso := a, monoidal := mon},sq⟩
    exact congrArg (Sigma.mk (β := fun t : ClassLift ρ => LiftClasses (braidedClasses t)) τ)
      (Quotient.sound hm)

end CatLib.ModularDataEquiv
