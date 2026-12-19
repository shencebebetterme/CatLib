/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:18:34 +08:00
-/
module

public import CatLib.TensorCategory.Center.SectionEvaluation

/-! # Transport of evaluated maps with negative coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.SectionTransport
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
local notation "N" => reverseBraided (A := C)
variable {K : Center C ⥤ Center C} [K.Monoidal] (e : reverseBraided (A := C) ⋙ K ≅ reverseBraided (A := C))
    {Z W U : Center C} {A B : C}
variable {M : Type*} [Category* M] [MonoidalLeftAction C M] {m n p : M}

/-- A pair of maps obtained by evaluating a central arrow before and
after transport. The auxiliary coefficient A need not be an internal Hom. -/
def Moves (Z W : Center C) (f : Z.1 ⊙ₗ m ⟶ W.1 ⊙ₗ n)
    (g : (K.obj Z).1 ⊙ₗ m ⟶ (K.obj W).1 ⊙ₗ n) : Prop :=
  ∃ (A : C) (a : A ⊙ₗ m ⟶ n) (d : Z ⟶ W ⊗ (N).obj A),
    f = evaluate d.f a ∧ g = evaluate (move e d).f a

variable {e}
namespace Moves

theorem coeff (h : ModuleInternalHom C m n A) {f : Z.1 ⊙ₗ m ⟶ W.1 ⊙ₗ n}
    {g : (K.obj Z).1 ⊙ₗ m ⟶ (K.obj W).1 ⊙ₗ n} (t : Moves e Z W f g) :
    ∃ d : Z ⟶ W ⊗ (N).obj A, f = evaluate d.f h.eval ∧ g = evaluate (move e d).f h.eval := by
  obtain ⟨B,b,u,rfl,rfl⟩ := t
  obtain ⟨v,rfl⟩ := h.homEquiv.surjective b
  refine ⟨u ≫ W ◁ (N).map v,?_,?_⟩
  · change _ = evaluate (u.f ≫ W.1 ◁ v) h.eval
    rw [evaluate_coeff,h.homEquiv_eq]
    rfl
  · rw [move_coeff]
    change _ = evaluate ((move e u).f ≫ (K.obj W).1 ◁ v) h.eval
    rw [evaluate_coeff,h.homEquiv_eq]
    rfl

theorem unique [RigidCategory C] (h : ModuleInternalHom C m n A)
    {f : Z.1 ⊙ₗ m ⟶ W.1 ⊙ₗ n} {g g' : (K.obj Z).1 ⊙ₗ m ⟶ (K.obj W).1 ⊙ₗ n}
    (t : Moves e Z W f g) (u : Moves e Z W f g') : g = g' := by
  obtain ⟨d,r,s⟩ := t.coeff h
  obtain ⟨d',r',s'⟩ := u.coeff h
  have a := r.symm.trans r'
  rw [evaluate_hom,evaluate_hom] at a
  have b : d = d' := Center.ext _ _ ((h.actTarget W.1 (W.1ᘁ)).homEquiv.injective a)
  rw [s,s',b]

variable [NatTrans.IsMonoidal e.hom]

theorem plain (e : reverseBraided (A := C) ⋙ K ≅ reverseBraided (A := C))
    [NatTrans.IsMonoidal e.hom] (f : Z ⟶ W) (a : m ⟶ n) :
    Moves e Z W (f.f ⊵ₗ m ≫ W.1 ⊴ₗ a) ((K.map f).f ⊵ₗ m ≫ (K.obj W).1 ⊴ₗ a) := by
  refine ⟨𝟙_ C,(λₗ[C] m).hom ≫ a,f ≫ (ρ_ W).inv ≫ W ◁ ε (N),?_,?_⟩
  · rw [Center.comp_f,Center.comp_f,Center.rightUnitor_inv_f]
    exact (evaluate_plain f.f a).symm
  · rw [move_plain]
    rw [Center.comp_f,Center.comp_f,Center.rightUnitor_inv_f]
    exact (evaluate_plain (K.map f).f a).symm

theorem comp {f : Z.1 ⊙ₗ m ⟶ W.1 ⊙ₗ n} {g : (K.obj Z).1 ⊙ₗ m ⟶ (K.obj W).1 ⊙ₗ n}
    {f' : W.1 ⊙ₗ n ⟶ U.1 ⊙ₗ p} {g' : (K.obj W).1 ⊙ₗ n ⟶ (K.obj U).1 ⊙ₗ p}
    (t : Moves e Z W f g) (u : Moves e W U f' g') : Moves e Z U (f ≫ f') (g ≫ g') := by
  obtain ⟨A,a,d,rfl,rfl⟩ := t
  obtain ⟨B,b,c,rfl,rfl⟩ := u
  refine ⟨B ⊗ A,(αₗ B A m).hom ≫ B ⊴ₗ a ≫ b,
    d ≫ c ▷ (N).obj A ≫ (α_ _ _ _).hom ≫ U ◁ μ (N) B A,?_,?_⟩
  · exact (evaluate_comp d.f c.f a b).symm
  · rw [move_comp]
    exact (evaluate_comp (move e d).f (move e c).f a b).symm

variable (e)
theorem map (f : Z ⟶ W) (m : M) :
    Moves e Z W (f.f ⊵ₗ m) ((K.map f).f ⊵ₗ m) := by
  simpa only [actionHomRight_id,Category.comp_id] using plain e f (𝟙 m)

theorem act (Z : Center C) (a : m ⟶ n) :
    Moves e Z Z (Z.1 ⊴ₗ a) ((K.obj Z).1 ⊴ₗ a) := by
  simpa only [K.map_id,Center.id_f,id_actionHomLeft,Category.id_comp] using plain e (𝟙 Z) a

theorem identity (Z : Center C) (m : M) : Moves e Z Z (𝟙 (Z.1 ⊙ₗ m)) (𝟙 _) := by
  simpa only [actionHomRight_id] using act e Z (𝟙 m)

omit [NatTrans.IsMonoidal e.hom] in
theorem shift (Z : Center C) (A : C) (m : M) :
    Moves e (Z ⊗ (N).obj A) Z (αₗ Z.1 A m).hom
      ((δ K Z ((N).obj A)).f ⊵ₗ m ≫ (αₗ (K.obj Z).1 (K.obj ((N).obj A)).1 m).hom ≫
        (K.obj Z).1 ⊴ₗ (e.hom.app A).f ⊵ₗ m) := by
  refine ⟨A,𝟙 _,𝟙 _,?_,?_⟩
  · simp [evaluate]
    erw [actionHomRight_id,Category.comp_id]
    rfl
  · simp [evaluate,move]
    erw [actionHomRight_id,Category.comp_id]

variable {e}
omit [NatTrans.IsMonoidal e.hom] in
theorem left (X : Center C) {f : Z.1 ⊙ₗ m ⟶ W.1 ⊙ₗ n}
    {g : (K.obj Z).1 ⊙ₗ m ⟶ (K.obj W).1 ⊙ₗ n} (t : Moves e Z W f g) :
    Moves e (X ⊗ Z) (X ⊗ W)
      ((αₗ X.1 Z.1 m).hom ≫ X.1 ⊴ₗ f ≫ (αₗ X.1 W.1 n).inv)
      ((δ K X Z).f ⊵ₗ m ≫ (αₗ (K.obj X).1 (K.obj Z).1 m).hom ≫ (K.obj X).1 ⊴ₗ g ≫
        (αₗ (K.obj X).1 (K.obj W).1 n).inv ≫ (μ K X W).f ⊵ₗ n) := by
  obtain ⟨A,a,d,rfl,rfl⟩ := t
  refine ⟨A,a,X ◁ d ≫ (α_ _ _ _).inv,?_,?_⟩
  · rw [Center.comp_f,Center.associator_inv_f]
    exact (evaluate_left X.1 d.f a).symm
  · let L := move e (X ◁ d ≫ (α_ X W ((N).obj A)).inv)
    have h : L = (δ K X Z ≫ K.obj X ◁ move e d ≫ (α_ _ _ _).inv) ≫ μ K X W ▷ (N).obj A := by
      rw [← move_left,Category.assoc,← comp_whiskerRight,Functor.Monoidal.δ_μ,
        id_whiskerRight,Category.comp_id]
    unfold L at h
    have t := congrArg Center.Hom.f h
    simp only [Center.comp_f,Center.whiskerRight_f,Center.associator_inv_f,Center.whiskerLeft_f] at t
    erw [t,evaluate_post _ _ (μ K X W).f,evaluate_pre (δ K X Z).f,
      evaluate_left (K.obj X).1 (move e d).f]
    simp only [Category.assoc]

end Moves
end CatLib.SectionTransport
