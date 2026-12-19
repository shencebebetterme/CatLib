/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:25:03 +08:00
-/
module

public import CatLib.TensorCategory.Center.TransportLinearity

/-! # Comparing the central action and positive induction -/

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
    {M : Type*} [Category* M] [MonoidalLeftAction C M]
    {Z W Y T : Center C} {m n : M}
local notation "N" => reverseBraided (A := C)
local notation "P" => Center.ofBraided C

/-- Use both crossings to multiply two comparisons. -/
def combine (Z W Y T : Center C) (f : Z.1 ⊙ₗ m ⟶ Y.1 ⊙ₗ m) (g : W.1 ⊙ₗ m ⟶ T.1 ⊙ₗ m) :
    (Z.1 ⊗ W.1) ⊙ₗ m ⟶ (Y.1 ⊗ T.1) ⊙ₗ m :=
  leftActionMap Z.1 W T g ≫ (β_ Z T).hom.f ⊵ₗ m ≫ leftActionMap T.1 Z Y f ≫
    (β_ Y T).inv.f ⊵ₗ m

variable {K : Center C ⥤ Center C} [K.Braided]
    {e : reverseBraided (A := C) ⋙ K ≅ reverseBraided (A := C)} [NatTrans.IsMonoidal e.hom]

theorem Moves.combine {f : Z.1 ⊙ₗ m ⟶ Y.1 ⊙ₗ m} {g : W.1 ⊙ₗ m ⟶ T.1 ⊙ₗ m}
    {f' : (K.obj Z).1 ⊙ₗ m ⟶ (K.obj Y).1 ⊙ₗ m}
    {g' : (K.obj W).1 ⊙ₗ m ⟶ (K.obj T).1 ⊙ₗ m}
    (a : Moves e Z Y f f') (b : Moves e W T g g') :
    Pair e Z W Y T (combine Z W Y T f g)
      (combine (K.obj Z) (K.obj W) (K.obj Y) (K.obj T) f' g') :=
  (Pair.left Z b).comp ((Pair.braid e Z T m).comp ((Pair.left T a).comp (Pair.braid_inv e Y T m)))

/-- The action of F(Z) compares with positive induction on the
underlying object of G(Z). -/
structure Comparison (M : Type*) [Category* M] [MonoidalLeftAction C M]
    (F G : Center C ⥤ Center C) [F.Monoidal] [G.Monoidal] where
  iso (Z : Center C) (m : M) : (F.obj Z).1 ⊙ₗ m ≅ (G.obj Z).1 ⊙ₗ m
  natural (Z : Center C) {m n : M} (u : m ⟶ n) :
    (F.obj Z).1 ⊴ₗ u ≫ (iso Z n).hom = (iso Z m).hom ≫ (G.obj Z).1 ⊴ₗ u
  central {Z W : Center C} (f : Z ⟶ W) (m : M) :
    (F.map f).f ⊵ₗ m ≫ (iso W m).hom = (iso Z m).hom ≫ (G.map f).f ⊵ₗ m
  linear (Z : Center C) (X : C) (m : M) :
    (αₗ (F.obj Z).1 X m).hom ≫ (iso Z (X ⊙ₗ m)).hom =
      through (reverseBraided.obj X) (F.obj Z) (G.obj Z) (iso Z m).hom ≫ (αₗ (G.obj Z).1 X m).hom
  tensor (Z W : Center C) (m : M) :
    (μ F Z W).f ⊵ₗ m ≫ (iso (Z ⊗ W) m).hom =
      combine (F.obj Z) (F.obj W) (G.obj Z) (G.obj W) (iso Z m).hom (iso W m).hom ≫
        (μ G Z W).f ⊵ₗ m

variable {F G : Center C ⥤ Center C} [F.Monoidal] [G.Monoidal]
    (a : Comparison M F G) (e : reverseBraided (A := C) ⋙ K ≅ reverseBraided (A := C))
    [NatTrans.IsMonoidal e.hom]

include a e in
theorem Comparison.transport [RigidCategory C]
    (r : ∀ m n : M, ∃ A, Nonempty (ModuleInternalHom C m n A))
    (c : ∀ Z m, Compatible (F.obj Z) (G.obj Z) (a.iso Z m).hom) :
    Nonempty (Comparison M (F ⋙ K) (G ⋙ K)) := by
  choose b t using fun Z m => Compatible.move_iso e r (a.iso Z m) (c Z m)
  refine ⟨{ iso := b, natural := ?_,central := ?_,linear := ?_,tensor := ?_ }⟩
  · intro Z m n u
    obtain ⟨_,⟨h⟩⟩ := r m n
    have v := (Moves.act e (F.obj Z) u).comp (t Z n)
    rw [a.natural] at v
    exact v.unique h ((t Z m).comp (Moves.act e (G.obj Z) u))
  · intro Z W f m
    obtain ⟨_,⟨h⟩⟩ := r m m
    have v := (Moves.map e (F.map f) m).comp (t W m)
    rw [a.central] at v
    exact v.unique h ((t Z m).comp (Moves.map e (G.map f) m))
  · intro Z X m
    obtain ⟨_,⟨h⟩⟩ := r m (X ⊙ₗ m)
    exact transfer_linearity e h (t Z m) (t Z _) (a.linear Z X m)
  · intro Z W m
    obtain ⟨_,⟨h⟩⟩ := r m m
    have v := (Moves.map e (μ F Z W) m).comp (t (Z ⊗ W) m)
    rw [a.tensor] at v
    have q := v.unique h (Moves.comp ((t Z m).combine (t W m)) (Moves.map e (μ G Z W) m))
    have z := (μ K (F.obj Z) (F.obj W)).f ⊵ₗ m ≫= q
    simp only [Category.assoc] at z
    rw [← comp_actionHomLeft_assoc (μ K _ _).f (δ K _ _).f,← Center.comp_f,
      Functor.Monoidal.μ_δ,Center.id_f,id_actionHomLeft,Category.id_comp] at z
    simp only [Functor.comp_obj,Functor.LaxMonoidal.comp_μ,Center.comp_f,
      comp_actionHomLeft,Category.assoc]
    exact z
end CatLib.SectionTransport
