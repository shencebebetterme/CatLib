module

public import CatLib.TQFT.PlanarRelations
public import CatLib.TensorCategory.Pivotal.DiagramTraceTensor

/-!
# Closing typed planar diagrams

The opposite bend at a word `X` is the usual bend at `reverse X` together
with the structural wire for `reverse (reverse X) = X`. This gives actual
closed diagrams before choosing a target category. Their evaluations use
the convention of EGNO, *Tensor Categories*, §4.7. Closing a strand on
the right computes the left trace. For the change of cut, see also
Barrett–Westbury, *Spherical categories*, §2.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.TQFT.Planar
open Word FusionCenter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} {Q : Word ι → Word ι → Type*} {R : Rules Q}
  {X Y A B : Word ι}
local notation "I" => 𝟙_ (Word ι)

/-- The opposite cup `𝟙 → X⁺ ⊗ X` uses the wire `X⁺⁺ → X`. -/
def oppositeCup (X : Word ι) : Planar Q I (reverse X ⊗ X) :=
  .seq (.cup (reverse X)) (left _ (.wire (eqToHom (reverse_reverse X))))

/-- The opposite cap `X ⊗ X⁺ → 𝟙` uses the inverse wire `X → X⁺⁺`. -/
def oppositeCap (X : Word ι) : Planar Q (X ⊗ reverse X) I :=
  .seq ((wire (eqToHom (reverse_reverse X).symm)).right _) (.cap (reverse X))

/-- Close `f : X → X` using a return strand `X⁺` on the right. -/
def leftTrace (f : Planar Q X X) : Planar Q I I :=
  .seq (.cup X) (.seq (f.right (reverse X)) (oppositeCap X))

/-- Close `f : X → X` using a return strand `X⁺` on the left. -/
def rightTrace (f : Planar Q X X) : Planar Q I I :=
  .seq (oppositeCup X) (.seq (left (reverse X) f) (.cap X))

/-- Close the right block of `A ⊗ X → B ⊗ X`, leaving `A → B`. -/
def closeRight (f : Planar Q (A ⊗ X) (B ⊗ X)) : Planar Q A B :=
  .seq (.wire (ρ_ A).inv) <| .seq (left A (.cup X)) <| .seq (.wire (α_ _ _ _).inv) <|
    .seq (f.right (reverse X)) <| .seq (.wire (α_ _ _ _).hom) <|
      .seq (left B (oppositeCap X)) (.wire (ρ_ B).hom)

/-- Close the left block of `X ⊗ A → X ⊗ B`, leaving `A → B`. -/
def closeLeft (f : Planar Q (X ⊗ A) (X ⊗ B)) : Planar Q A B :=
  .seq (.wire (λ_ A).inv) <| .seq ((oppositeCup X).right A) <| .seq (.wire (α_ _ _ _).hom) <|
    .seq (left (reverse X) f) <| .seq (.wire (α_ _ _ _).inv) <|
      .seq ((cap X).right B) (.wire (λ_ B).hom)

/-- Planar moves under a left trace induce moves of closed diagrams. -/
theorem Related.leftTrace {f g : Planar Q X X} (h : Related R f g) :
    Related R f.leftTrace g.leftTrace :=
  .seq (.refl _) (.seq (.tensor h (.refl _)) (.refl _))

/-- Planar moves under a right trace induce moves of closed diagrams. -/
theorem Related.rightTrace {f g : Planar Q X X} (h : Related R f g) :
    Related R f.rightTrace g.rightTrace :=
  .seq (.refl _) (.seq (.tensor (.refl _) h) (.refl _))

/-- Right partial closure descends to diagrams modulo `Related R`. -/
theorem Related.closeRight {f g : Planar Q (A ⊗ X) (B ⊗ X)} (h : Related R f g) :
    Related R f.closeRight g.closeRight :=
  .seq (.refl _) (.seq (.refl _) (.seq (.refl _) (.seq (.tensor h (.refl _)) (.refl _))))

/-- Left partial closure descends to diagrams modulo `Related R`. -/
theorem Related.closeLeft {f g : Planar Q (X ⊗ A) (X ⊗ B)} (h : Related R f g) :
    Related R f.closeLeft g.closeLeft :=
  .seq (.refl _) (.seq (.refl _) (.seq (.refl _) (.seq (.tensor (.refl _) h) (.refl _))))

section Substitution
variable {P : Word ι → Word ι → Type*} (σ : ∀ {A B}, Q A B → Planar P A B)

/-- Replacing the coupons in a closed diagram leaves its return strand fixed. -/
@[simp] theorem subst_leftTrace (f : Planar Q X X) :
    f.leftTrace.subst σ = (f.subst σ).leftTrace := rfl

/-- Substitution commutes with the opposite closure of `f : X → X`. -/
@[simp] theorem subst_rightTrace (f : Planar Q X X) :
    f.rightTrace.subst σ = (f.subst σ).rightTrace := rfl

/-- The free ports `A → B` of a partial right closure survive substitution. -/
@[simp] theorem subst_closeRight (f : Planar Q (A ⊗ X) (B ⊗ X)) :
    f.closeRight.subst σ = (f.subst σ).closeRight := rfl

/-- The free ports `A → B` of a partial left closure survive substitution. -/
@[simp] theorem subst_closeLeft (f : Planar Q (X ⊗ A) (X ⊗ B)) :
    f.closeLeft.subst σ = (f.subst σ).closeLeft := rfl

end Substitution

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (F : ι → C) (p : PivotalStructure C) (a : Assignment F Q)
local notation "E" => Word.eval F

/-- The opposite cap evaluates to the pivotal cap with its returning
strand identified by `d_X : ⟦X⁺⟧ ≅ ⟦X⟧ᘁ`. -/
theorem eval_oppositeCap (X : Word ι) :
    eval F p a (oppositeCap X) =
      E X ◁ (reversal F p X).hom ≫ bidualCap (X := E X) (p.iso.app (E X)) := by
  unfold oppositeCap
  rw [eval_seq, eval_right]
  let e := eqToIso (congrArg E (reverse_reverse X))
  let d := reversal F p X
  have t : eval F p a (wire (eqToHom (reverse_reverse X).symm)) = e.inv := by
    simp only [eval, eqToHom_map]
    rfl
  rw [t]
  change e.inv ▷ E (reverse X) ≫ (reversal F p (reverse X)).hom ▷ E (reverse X) ≫
    ε_ (E (reverse X)) (E (reverse X))ᘁ = _
  rw [reversal_reverse]
  change e.inv ▷ _ ≫ (e.hom ≫ p.iso.hom.app (E X) ≫ d.homᘁ) ▷ E (reverse X) ≫ _ = _
  rw [← comp_whiskerRight_assoc, Iso.inv_hom_id_assoc, comp_whiskerRight, Category.assoc,
    rightAdjointMate_comp_evaluation]
  exact (whisker_exchange_assoc (p.iso.hom.app (E X)) d.hom _).symm

/-- The opposite cup evaluates to the pivotal cup with its returning
strand identified by `d_X⁻¹ : ⟦X⟧ᘁ ≅ ⟦X⁺⟧`. -/
theorem eval_oppositeCup (X : Word ι) :
    eval F p a (oppositeCup X) =
      rotationCup p (E X) ≫ (reversal F p X).inv ▷ E X := by
  unfold oppositeCup
  rw [eval_seq, eval_left]
  let e := eqToIso (congrArg E (reverse_reverse X))
  let d := reversal F p X
  have t : eval F p a (wire (eqToHom (reverse_reverse X))) = e.hom := by
    simp only [eval, eqToHom_map]
    rfl
  rw [t]
  change (η_ (E (reverse X)) (E (reverse X))ᘁ ≫
    E (reverse X) ◁ (reversal F p (reverse X)).inv) ≫ E (reverse X) ◁ e.hom = _
  rw [reversal_reverse]
  change (η_ (E (reverse X)) (E (reverse X))ᘁ ≫
    E (reverse X) ◁ ((d.invᘁ ≫ p.iso.inv.app (E X)) ≫ e.inv)) ≫ _ = _
  rw [Category.assoc, ← whiskerLeft_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    whiskerLeft_comp, ← Category.assoc, coevaluation_comp_rightAdjointMate, Category.assoc,
    ← whisker_exchange, ← Category.assoc]
  rfl

/-- Closing the diagram on the right computes `p.leftTrace ⟦f⟧`. -/
theorem eval_leftTrace (f : Planar Q X X) :
    eval F p a f.leftTrace = p.leftTrace (eval F p a f) := by
  unfold leftTrace
  rw [eval_seq, eval_seq, eval_right, eval_oppositeCap]
  let d := reversal F p X
  change (η_ (E X) (E X)ᘁ ≫ E X ◁ d.inv) ≫ eval F p a f ▷ E (reverse X) ≫
      E X ◁ d.hom ≫ _ = (leftQuantumTrace (eval F p a f ≫ (p.iso.app (E X)).hom)).asHom
  rw [leftQuantumTrace_eq_closure, Category.assoc, whisker_exchange_assoc,
    ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- Closing the diagram on the left computes `p.rightTrace ⟦f⟧`. -/
theorem eval_rightTrace (f : Planar Q X X) :
    eval F p a f.rightTrace = p.rightTrace (eval F p a f) := by
  unfold rightTrace
  rw [eval_seq, eval_seq, eval_left, eval_oppositeCup]
  let d := reversal F p X
  change (rotationCup p (E X) ≫ d.inv ▷ E X) ≫ E (reverse X) ◁ eval F p a f ≫
    d.hom ▷ E X ≫ ε_ (E X) (E X)ᘁ = _
  rw [Category.assoc, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]
  rfl

/-- Evaluating a diagram after closing its rightmost block computes
the pivotal partial trace `p.closeRight` with the remaining ports unchanged. -/
theorem eval_closeRight (f : Planar Q (A ⊗ X) (B ⊗ X)) :
    eval F p a f.closeRight =
      p.closeRight (A := E A) (B := E B) (X := E X) (eval F p a f) := by
  let d := reversal F p X
  let u := η_ (E X) (E X)ᘁ
  let v := bidualCap (X := E X) (p.iso.app (E X))
  let g : E A ⊗ E X ⟶ E B ⊗ E X := eval F p a f
  calc
    _ = closeRightWith (u ≫ E X ◁ d.inv) (E X ◁ d.hom ≫ v) g := by
      unfold closeRight
      simp only [eval_seq, eval_left, eval_right, eval_oppositeCap]
      change (ρ_ (E A)).inv ≫ E A ◁ (u ≫ E X ◁ d.inv) ≫ (α_ _ _ _).inv ≫
        g ▷ E (reverse X) ≫ (α_ _ _ _).hom ≫ E B ◁ (E X ◁ d.hom ≫ v) ≫ (ρ_ (E B)).hom = _
      dsimp only [closeRightWith]
      monoidal
    _ = _ := by
      rw [closeRightWith_slide, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
        whiskerLeft_id, Category.id_comp]
      rfl

/-- Evaluating a diagram after closing its leftmost block computes
the pivotal partial trace `p.closeLeft` with the remaining ports unchanged. -/
theorem eval_closeLeft (f : Planar Q (X ⊗ A) (X ⊗ B)) :
    eval F p a f.closeLeft =
      p.closeLeft (A := E A) (B := E B) (X := E X) (eval F p a f) := by
  let d := reversal F p X
  let u := rotationCup p (E X)
  let v := ε_ (E X) (E X)ᘁ
  let g : E X ⊗ E A ⟶ E X ⊗ E B := eval F p a f
  calc
    _ = closeLeftWith (u ≫ d.inv ▷ E X) (d.hom ▷ E X ≫ v) g := by
      unfold closeLeft
      simp only [eval_seq, eval_left, eval_right, eval_oppositeCup]
      change (λ_ (E A)).inv ≫ (u ≫ d.inv ▷ E X) ▷ E A ≫ (α_ _ _ _).hom ≫
        E (reverse X) ◁ g ≫ (α_ _ _ _).inv ≫ (d.hom ▷ E X ≫ v) ▷ E B ≫ (λ_ (E B)).hom = _
      dsimp only [closeLeftWith]
      monoidal
    _ = _ := by
      rw [closeLeftWith_slide, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
        id_whiskerRight, Category.id_comp]
      rfl

/-- The loop on the signed word `X` evaluates to the pivotal dimension of `⟦X⟧`. -/
theorem eval_loop (X : Word ι) :
    eval F p a (id X).leftTrace = (p.dim (E X)).asHom := by
  rw [eval_leftTrace, eval_id, p.leftTrace_id]

/-- Cyclicity moves the cut on the loop `X → Y → X` to the `Y` strand. -/
theorem eval_cyclic (f : Planar Q X Y) (g : Planar Q Y X) :
    eval F p a (f.seq g).leftTrace = eval F p a (g.seq f).leftTrace := by
  rw [eval_leftTrace, eval_leftTrace, eval_seq, eval_seq]
  exact pivotalEndTrace_cyclic p _ _

/-- On the sphere one may move the exterior through the `X` strand. -/
theorem eval_changeSide (hp : p.IsTraceSpherical) (f : Planar Q X X) :
    eval F p a f.leftTrace = eval F p a f.rightTrace := by
  rw [eval_leftTrace, eval_rightTrace]
  exact hp _

/-- On the sphere one may also recut `f ≫ g` at the opposite side of `g ≫ f`. -/
theorem eval_changeCut (hp : p.IsTraceSpherical) (f : Planar Q X Y) (g : Planar Q Y X) :
    eval F p a (f.seq g).leftTrace = eval F p a (g.seq f).rightTrace :=
  (eval_cyclic F p a f g).trans (eval_changeSide F p a hp _)

/-- The two outside regions of a diagram on `X ⊗ Y` give the same spherical value. -/
theorem eval_changeExterior (hp : p.IsTraceSpherical) (f : Planar Q (X ⊗ Y) (X ⊗ Y)) :
    eval F p a f.closeRight.leftTrace = eval F p a f.closeLeft.rightTrace := by
  rw [eval_leftTrace, eval_rightTrace, eval_closeRight, eval_closeLeft]
  exact hp.changeExterior _

end CatLib.TQFT.Planar
