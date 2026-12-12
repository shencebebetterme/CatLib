module

public import CatLib.TQFT.RibbonPresentation
public import CatLib.TQFT.RibbonSubstitution

/-!
# Planar diagrams inside a ribbon presentation

A substitution `q ↦ σ(q)` between planar presentations gives a strong
monoidal functor as soon as the substituted relations hold in the target
quotient. Its unit and tensor comparisons are identities on boundary words.
The substitution fixing every coupon gives the planar inclusion into a
ribbon presentation. Restricting ribbon evaluation to this functor recovers
pivotal evaluation for the induced pivot `θ ≫ u`.

See Joyal and Street, *The geometry of tensor calculus I*, and Reshetikhin
and Turaev, *Ribbon graphs and their invariants derived from quantum groups*.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.TQFT
open Planar
universe u v w
variable {ι : Type u} {Q : Word ι → Word ι → Type v} {P : Word ι → Word ι → Type w}
    {X Y : Word ι}
set_option backward.isDefEq.respectTransparency false

namespace Presented
variable (R : Rules Q) (T : Rules P) (σ : ∀ {A B}, Q A B → Planar P A B)

/-- Check the generating relations `R` in the quotient by `T`.
The substituted moves may be derivable by several steps. -/
def Respects : Prop :=
  ∀ {A B} {f g : Planar Q A B}, R f g → Related T (f.subst σ) (g.subst σ)

variable (h : Respects R T σ)

/-- Change the coupons of a presentation by `[f] ↦ [f.subst σ]`. -/
def substitute : Presented R ⥤ Presented T where
  obj A := ⟨A.word⟩
  map := Quotient.map (Planar.subst σ) (fun _ _ e => Related.map_subst σ h e)
  map_id _ := rfl
  map_comp := by rintro _ _ _ ⟨f⟩ ⟨g⟩; rfl

local notation "G" => substitute R T σ h

@[simp] theorem substitute_map (f : Planar Q X Y) :
    (G).map (ofDiagram R f) = ofDiagram T (f.subst σ) := rfl

/-- Substitution preserves the two adjacent blocks of `f ⊗ g`. -/
theorem substitute_tensor {A B U V : Presented R} (f : A ⟶ B) (g : U ⟶ V) :
    (G).map (f ⊗ₘ g) = (G).map f ⊗ₘ (G).map g := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  rfl

instance substituteMonoidal : (G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := by
      rintro A B ⟨f⟩ U
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl
    μIso_hom_natural_right := by
      rintro A B U ⟨f⟩
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl
    associativity := by
      intro A B U
      simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      rfl
    left_unitality := by
      intro A
      simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]
      rfl
    right_unitality := by
      intro A
      simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp]
      rfl }

/-- A cup is preserved with the chosen dual `A⁺`. -/
theorem substitute_cup (A : Presented R) :
    (G).map (η_ A (Aᘁ)) = η_ ((G).obj A) (((G).obj A)ᘁ) := rfl

/-- A cap is preserved with the chosen dual `A⁺`. -/
theorem substitute_cap (A : Presented R) :
    (G).map (ε_ A (Aᘁ)) = ε_ ((G).obj A) (((G).obj A)ᘁ) := rfl

/-- Substitution transports the actual right mate `fᘁ` in the quotient. -/
theorem substitute_mate {A B : Presented R} (f : A ⟶ B) :
    (G).map (fᘁ) = ((G).map f)ᘁ := by
  induction f using Quotient.inductionOn
  rfl

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (F : ι → C) (p : PivotalStructure C) (a : Assignment F P)
    (ht : ∀ {A B} {f g : Planar P A B}, T f g → eval F p a f = eval F p a g)

include h ht in
/-- Every interpretation of `T` induces an interpretation of `R` by evaluating `σ(q)`. -/
theorem substitute_sound {f g : Planar Q X Y} (e : R f g) :
    eval F p (fun q => eval F p a (σ q)) f = eval F p (fun q => eval F p a (σ q)) g := by
  rw [← eval_subst, ← eval_subst]
  exact Related.sound F p a ht (h e)

/-- Evaluating substituted diagrams agrees with changing the coupon assignment
at the level of functors `Presented R ⥤ C`. -/
theorem substitute_evaluate :
    (G) ⋙ evaluate T F p a ht =
      evaluate R F p (fun q => eval F p a (σ q)) (substitute_sound R T σ h F p a ht) := by
  refine Functor.hext (fun _ => rfl) ?_
  rintro _ _ ⟨f⟩
  exact heq_of_eq (eval_subst F p a σ f)

end Presented

/-- Regard a planar expression as a ribbon diagram by retaining each original coupon. -/
def Planar.toRibbon (f : Planar Q X Y) : RibbonDiagram Q X Y :=
  f.subst (fun q => RibbonDiagram.coupon q)

@[simp] theorem Planar.toRibbon_mate (f : Planar Q X Y) :
    f.mate.toRibbon = f.toRibbon.mate := rfl

namespace Ribbons
variable (R : Rules Q) (S : Rules (RibbonGenerator Q))

/-- A planar move must hold in the ribbon quotient after inserting its coupons. -/
abbrev IncludesPlanar : Prop :=
  Presented.Respects R (withRibbon S) (fun q => RibbonDiagram.coupon q)

/-- The strong monoidal functor adjoining ribbon crossings and twists.
The target may impose additional identifications among planar morphisms. -/
abbrev planarInclusion (h : IncludesPlanar R S) : Presented R ⥤ Ribbons S :=
  Presented.substitute R (withRibbon S) (fun q => RibbonDiagram.coupon q) h

instance planarInclusionMonoidal (h : IncludesPlanar R S) :
    (planarInclusion R S h).Monoidal :=
  Presented.substituteMonoidal R (withRibbon S) (fun q => RibbonDiagram.coupon q) h

/-- The basic planar presentation maps to every ribbon presentation. -/
abbrev fromPlanar : Presented (Q := Q) (fun _ _ => False) ⥤ Ribbons S :=
  planarInclusion (fun _ _ => False) S (fun e => False.elim e)

instance fromPlanarMonoidal : (fromPlanar S).Monoidal :=
  planarInclusionMonoidal (fun _ _ => False) S (fun e => False.elim e)

@[simp] theorem planarInclusion_map (h : IncludesPlanar R S) (f : Planar Q X Y) :
    (planarInclusion R S h).map (Presented.ofDiagram R f) = classOf S f.toRibbon := rfl

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    (F : ι → C) (r : RibbonStructure C) (a : Assignment F Q)
    (hs : ∀ {A B} {f g : RibbonDiagram Q A B}, S f g →
      RibbonDiagram.eval F r a f = RibbonDiagram.eval F r a g)
local notation "p" => r.toBraidingTwist.toPivotal

/-- On planar expressions ribbon evaluation is the pivotal interpretation
for the pivot `θ ≫ u`, including all nested cups and caps. -/
theorem eval_toRibbon (f : Planar Q X Y) :
    RibbonDiagram.eval F r a f.toRibbon = eval F p a f :=
  eval_subst F p (RibbonDiagram.assignment F r a) (fun q => RibbonDiagram.coupon q) f

/-- The diagram class `[f.toRibbon]` evaluates to the pivotal value of `f`. -/
theorem evaluate_toRibbon (f : Planar Q X Y) :
    (evaluate S F r a hs).map (classOf S f.toRibbon) = eval F p a f :=
  eval_toRibbon F r a f

include hs in
/-- A model of the ribbon relations also respects the included planar relations. -/
theorem planar_sound (h : IncludesPlanar R S) {f g : Planar Q X Y} (e : R f g) :
    eval F p a f = eval F p a g := by
  rw [← evaluate_toRibbon S F r a hs, ← evaluate_toRibbon S F r a hs]
  exact congrArg (evaluate S F r a hs).map ((Presented.mk_eq_iff _ _ _).mpr (h e))

/-- Restricting the Reshetikhin–Turaev functor gives exactly the planar
evaluation functor, `ι ⋙ RT = ev`. -/
theorem planarInclusion_evaluate (h : IncludesPlanar R S) :
    planarInclusion R S h ⋙ evaluate S F r a hs =
      Presented.evaluate R F p a (planar_sound R S F r a hs h) := by
  refine Functor.hext (fun _ => rfl) ?_
  rintro _ _ ⟨f⟩
  exact heq_of_eq (evaluate_toRibbon S F r a hs f)

/-- Agreement on the basic planar quotient holds for any ribbon presentation `S`. -/
theorem fromPlanar_evaluate :
    fromPlanar S ⋙ evaluate S F r a hs =
      Presented.evaluate (fun _ _ => False) F p a (fun e => False.elim e) :=
  planarInclusion_evaluate (fun _ _ => False) S F r a hs (fun e => False.elim e)

end Ribbons
end CatLib.TQFT
