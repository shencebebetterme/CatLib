/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:42:43 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Graded.Simple

/-! # Condensation and generators in graded 2-vector spaces

A splitting of a nonunital 2-condensation monad is assembled out of
its fibrewise splittings. Conversely, a single nonempty grading detects
completeness of the ungraded model by taking constant families. We
also identify the generators, without assuming completeness.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.GradedTwoVect
open CategoryTheory Bicategory Limits
set_option backward.isDefEq.respectTransparency false
universe u w
variable {k : Type u} [Field k] {G : Type w} {X : GradedTwoVect k G} {e : X ⟶ X}
  (m : CondensationMonad e)

/-- Restriction of a special Frobenius structure to one grade. -/
def fibreMonad (g : G) : CondensationMonad (e g) where
  mul := m.mul g
  comul := m.comul g
  assoc := congrFun m.assoc g
  left_linear := congrFun m.left_linear g
  right_linear := congrFun m.right_linear g
  special := congrFun m.special g

/-- Evaluate a splitting in a single grade. -/
def fibreSplitting (s : m.Splitting) (g : G) : (fibreMonad m g).Splitting where
  target := s.target.obj g
  condensation := {
    f := s.condensation.f g
    g := s.condensation.g g
    retraction := ⟨s.condensation.retraction.i g, s.condensation.retraction.r g,
      congrFun s.condensation.retraction.retract g⟩ }
  iso := Pi.isoApp s.iso g
  mul := congrFun s.mul g
  comul := congrFun s.comul g

/-- A family of splittings gives a splitting, preserving multiplication
and comultiplication simultaneously. -/
def splitting (s : ∀ g, (fibreMonad m g).Splitting) : m.Splitting where
  target := ⟨fun g => (s g).target⟩
  condensation := {
    f := fun g => (s g).condensation.f
    g := fun g => (s g).condensation.g
    retraction := ⟨fun g => (s g).condensation.retraction.i,
      fun g => (s g).condensation.retraction.r,
      funext fun g => (s g).condensation.retraction.retract⟩ }
  iso := Pi.isoMk fun g => (s g).iso
  mul := funext fun g => (s g).mul
  comul := funext fun g => (s g).comul

theorem splitting_iff :
    Nonempty m.Splitting ↔ ∀ g, Nonempty (fibreMonad m g).Splitting :=
  ⟨fun ⟨s⟩ g => ⟨fibreSplitting m s g⟩, fun s => ⟨splitting m fun g => (s g).some⟩⟩

variable (k G)

theorem condensationComplete (h : IsCondensationComplete (TwoVect.{u,u+1} k)) :
    IsCondensationComplete (GradedTwoVect k G) :=
  fun m => (splitting_iff m).mpr fun _ => h _

theorem condensationComplete_iff [Nonempty G] :
    IsCondensationComplete (GradedTwoVect k G) ↔ IsCondensationComplete (TwoVect.{u,u+1} k) := by
  refine ⟨fun h X e m => ?_, condensationComplete k G⟩
  let A : GradedTwoVect k G := ⟨fun _ => X⟩
  let d : A ⟶ A := fun _ => e
  let M : CondensationMonad d := {
    mul := fun _ => m.mul
    comul := fun _ => m.comul
    assoc := funext fun _ => m.assoc
    left_linear := funext fun _ => m.left_linear
    right_linear := funext fun _ => m.right_linear
    special := funext fun _ => m.special }
  exact (splitting_iff M).mp (h M) (Classical.arbitrary G)

variable [Finite G] [IsAlgClosed k]

/-- The splitting condition for the ungraded model suffices for full
finite semisimplicity of the graded model. -/
theorem finiteSemisimple (h : IsCondensationComplete (TwoVect.{u,u+1} k)) :
    FiniteSemisimple k (GradedTwoVect k G) where
  toLocallyFiniteSemisimple := locallyFiniteSemisimple
  toHasAdjoints := hasAdjoints
  complete := ⟨hasFiniteSums, condensationComplete k G h⟩
  decomposition := hasSimpleDecompositions k G
  finiteSimples := finiteSimpleObjects k G

theorem finiteSemisimple_iff [Nonempty G] :
    FiniteSemisimple k (GradedTwoVect k G) ↔ FiniteSemisimple k (TwoVect.{u,u+1} k) := by
  rw [TwoVect.finiteSemisimple_iff_condensationComplete]
  exact ⟨fun _ => (condensationComplete_iff k G).mp
    (FiniteSemisimple.complete (k := k) (B := GradedTwoVect k G)).2, finiteSemisimple k G⟩

variable {k G}

/-- A graded object generates precisely when every grade occurs. -/
theorem generates_iff (X : GradedTwoVect k G) : Generates X ↔ ∀ g, 0 < rank X g := by
  classical
  constructor
  · intro h g
    let := simple_delta k g
    obtain ⟨n, P, s, ⟨c⟩⟩ := h (delta k g)
    have hf : ¬ IsZero c.f := fun hz => Simple.not_isZero (𝟙 (delta k g))
      (IsZero.of_epi c.retraction.r ((precomp (delta k g) c.g).map_isZero hz))
    obtain ⟨i, hi, hi'⟩ := (linked_iff P (delta k g)).mp ⟨c.f, hf⟩
    have e : i = g := by by_contra e; simp [e] at hi'
    subst i
    rw [(directSum_iff_rank (fun _ : Fin n => X) P).mp s] at hi
    by_contra! z
    simp [Nat.eq_zero_of_le_zero z] at hi
  · intro h
    apply generates_of_simples hasFiniteSums (hasSimpleDecompositions k G)
    intro Y hY
    obtain ⟨g, e⟩ := (simple_iff_delta Y).mp hY
    have hp : 0 < rank Y g := by rw [← (equivalent_iff _ _).mp e]; simp
    obtain ⟨f,hf⟩ := (linked_iff X Y).mpr ⟨g, h g, hp⟩
    let := HasAdjoints.isLeftAdjoint f
    let a := Bicategory.Adjunction.ofIsLeftAdjoint f
    let := counit_isSplitEpi k a hf
    exact ⟨⟨f, _, ⟨section_ a.counit, a.counit, IsSplitEpi.id _⟩⟩⟩

end CatLib.TwoCategory.GradedTwoVect
