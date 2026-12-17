/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:51:02 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.CoefficientEnd
public import CatLib.FusionCategory.Rigidity.Ocneanu

/-!
# Averaging over the last tensor factor

The central splitting of `𝟙 → F(I(𝟙))` induces partial averages of natural
families `t(X) : P ⊗ FX ⟶ Q ⊗ FX`. We express averaging by its graph so
that the same equations work for pointwise sums and for reassociated families.
The representing object does not require a pivotal structure or a positive trace.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7.
-/

@[expose] public section
noncomputable section

namespace CatLib.DavydovYetter

open CategoryTheory MonoidalCategory
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [MultifusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

local notation "A" => cochainEnd k F

/-- The splitting of the adjunction unit at the tensor unit used in
Davydov–Yetter averaging. Semisimplicity of the center suffices, as
does characteristic zero without extra hypotheses. -/
class HasSplitCentralUnit (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [MultifusionCategory k C] : Prop where
  split : IsSplitMono ((FusionCategory.centralInductionAdjunction k C).unit.app (𝟙_ (Center C)))

instance (priority := 100) [CharZero k] : HasSplitCentralUnit k C :=
  ⟨FusionCategory.centralInductionUnit_split k (𝟙_ (Center C))⟩

/-- The central retraction used for averaging. -/
def integral [HasSplitCentralUnit k C] : coinducedUnit k F ⟶ 𝟙_ (RelativeCenter F) := by
  let := HasSplitCentralUnit.split (k := k) (C := C)
  let := coaugmentation_split k F
  exact retraction (coaugmentation k F)

theorem coaugmentation_integral [HasSplitCentralUnit k C] :
    (coaugmentation k F).f ≫ (integral k F).f = 𝟙 (𝟙_ D) := by
  let := HasSplitCentralUnit.split (k := k) (C := C)
  let := coaugmentation_split k F
  exact congrArg (fun f => f.f) (IsSplitMono.id (coaugmentation k F))

/-- The identity section acts on `FX` by the unitor. -/
@[reassoc] theorem coaugmentation_evaluate (X : C) :
    (coaugmentation k F).f ▷ F.obj X ≫ evaluate k F X = (λ_ (F.obj X)).hom := by
  rw [evaluate, (coaugmentation k F).comm_assoc, ← whiskerLeft_comp_assoc, coaugmentation_projection]
  change ((λ_ (F.obj X)).hom ≫ (ρ_ (F.obj X)).inv) ≫
    F.obj X ◁ 𝟙 (𝟙_ D) ≫ (ρ_ (F.obj X)).hom = _
  simp

variable [HasSplitCentralUnit k C]

/-- The central retraction evaluates an end coefficient in the last tensor position. -/
def integrate {P Q : D} (f : P ⟶ Q ⊗ A) : P ⟶ Q :=
  f ≫ Q ◁ (integral k F).f ≫ (ρ_ Q).hom

/-- `a` is the average of `t` over the last argument, with a common representative
`f : P ⟶ Q ⊗ A` for evaluation and integration. -/
def Averages {P Q : D} (t : ∀ X : C, P ⊗ F.obj X ⟶ Q ⊗ F.obj X) (a : P ⟶ Q) : Prop :=
  ∃ f : P ⟶ Q ⊗ A, (∀ X, evaluateAt k F f X = t X) ∧ integrate k F f = a

/-- Every natural family with right-dualizable output has an average. -/
theorem exists_average [Preadditive D] [Linear k D] [F.Additive] [F.Linear k]
    [∀ X Y : D, Module.Finite k (X ⟶ Y)] {P Q : D} [HasRightDual Q]
    (t : ∀ X : C, P ⊗ F.obj X ⟶ Q ⊗ F.obj X)
    (ht : ∀ {X Y : C} (f : X ⟶ Y), P ◁ F.map f ≫ t Y = t X ≫ Q ◁ F.map f) :
    ∃ a, Averages k F t a := by
  let s : F ⋙ tensorLeft P ⟶ F ⋙ tensorLeft Q := { app := t, naturality := fun _ _ f => ht f }
  obtain ⟨g, hg⟩ := (coefficientEquiv k F P Q).surjective s
  exact ⟨_, g, fun X => by rw [← coefficientEquiv_app, hg], rfl⟩

/-- Averaging a constant family `a ▷ FX` returns `a`. -/
theorem averages_const {P Q : D} (a : P ⟶ Q) :
    Averages k F (fun X => a ▷ F.obj X) a := by
  refine ⟨a ≫ (ρ_ Q).inv ≫ Q ◁ (coaugmentation k F).f, ?_, ?_⟩
  · intro X
    rw [evaluateAt, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      associator_naturality_middle_assoc, ← whiskerLeft_comp, coaugmentation_evaluate]
    monoidal
  · simp only [integrate, Category.assoc, ← whiskerLeft_comp_assoc, coaugmentation_integral]
    monoidal

namespace Averages
variable {k F} {P Q P' Q' : D} {t u : ∀ X : C, P ⊗ F.obj X ⟶ Q ⊗ F.obj X}
    {a b : P ⟶ Q}

theorem congr (h : Averages k F t a) (he : ∀ X, t X = u X) : Averages k F u a :=
  (funext he : t = u) ▸ h

theorem unique [Preadditive D] [Linear k D] [F.Additive] [F.Linear k]
    [∀ X Y : D, Module.Finite k (X ⟶ Y)] [HasRightDual Q]
    (h : Averages k F t a) (h' : Averages k F t b) : a = b := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨g, hg, rfl⟩ := h'
  exact congrArg (integrate k F) (evaluateAt_ext k F fun X => (hf X).trans (hg X).symm)

theorem precomp (h : Averages k F t a) (f : P' ⟶ P) :
    Averages k F (fun X => f ▷ F.obj X ≫ t X) (f ≫ a) := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨f ≫ g, fun X => by simp only [← hg, evaluateAt, comp_whiskerRight, Category.assoc],
    by simp only [integrate, Category.assoc]⟩

theorem postcomp (h : Averages k F t a) (f : Q ⟶ Q') :
    Averages k F (fun X => t X ≫ f ▷ F.obj X) (a ≫ f) := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨g ≫ f ▷ A, ?_, ?_⟩
  · intro X
    dsimp only
    rw [← hg, evaluateAt, evaluateAt, comp_whiskerRight, Category.assoc,
      associator_naturality_left_assoc, ← whisker_exchange]
    simp only [Category.assoc]
  · simp only [integrate, Category.assoc, ← whisker_exchange_assoc]
    erw [rightUnitor_naturality]

theorem whiskerLeft (h : Averages k F t a) (T : D) :
    Averages k F (fun X => (α_ T P (F.obj X)).hom ≫ T ◁ t X ≫ (α_ T Q (F.obj X)).inv)
      (T ◁ a) := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨T ◁ g ≫ (α_ T Q A).inv, ?_, ?_⟩
  · intro X
    dsimp only
    rw [← hg, evaluateAt, evaluateAt]
    monoidal
  · unfold integrate
    monoidal

variable [Preadditive D] [MonoidalPreadditive D]

theorem add (h : Averages k F t a) (g : Averages k F u b) :
    Averages k F (fun X => t X + u X) (a + b) := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨g, hg, rfl⟩ := g
  refine ⟨f + g, ?_, ?_⟩
  · intro X
    dsimp only
    rw [← hf, ← hg]
    simp [evaluateAt]
  · simp [integrate]

end Averages
end CatLib.DavydovYetter
