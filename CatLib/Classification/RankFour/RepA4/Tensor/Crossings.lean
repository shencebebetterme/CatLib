/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:18:26 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Tensor.Multiplier
public import CatLib.FusionCategory.Pointed.TensorDefectRatio
public import CatLib.TensorCategory.Equivariantization.LineatorDefect

/-! # Intertwining triality by monoidal natural isomorphisms

The permutation of the lines gives natural isomorphisms comparing the
two actions. Their alternating tensor defects form a crossed homomorphism,
so every comparison can be made monoidal.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory CategoricalGroupAction TensorCategory LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D]
    [CategoricalGroupAction Three C] [TensorGroupAction ℂ Three C]
    [CategoricalGroupAction Three D] [TensorGroupAction ℂ Three D]
    {x : Klein → C} (hx : IsGroupOfSimples x)
    (rot : ∀ g a, Nonempty ((act C g).obj (x a) ≅ x (rotate g a)))
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ]
    (move : ∀ g a, Nonempty ((act D g).obj (F.obj (x a)) ≅ F.obj (x (rotate g a))))

include hx rot move in
theorem triality_monoidal :
    ∃ u : ∀ g : Three, F ⋙ act D g ≅ act C g ⋙ F, ∀ g, (u g).hom.IsMonoidal := by
  let (g : Three) : (act C g).Additive := Functor.additive_of_preserves_binary_products _
  let (g : Three) : (act D g).Additive := Functor.additive_of_preserves_binary_products _
  have iso (g : Three) : Nonempty (F ⋙ act D g ≅ act C g ⋙ F) :=
    hx.iso_on_lines ℂ (fun a => ⟨(move g a).some ≪≫ F.mapIso (rot g a).some.symm⟩)
  let e (g : Three) := (iso g).some
  choose j hj c using fun g => hx.tensorDefects ℂ (e g)
  have symmetric : ∀ g a b, j g a b = j g b a := by
    apply symmetric_triality j c
    intro g h a b
    have inv (z) := hx.isPointed _ (hx.simple z)
    have exchange := (hx.tensor_iso b a).some ≪≫
      eqToIso (congrArg x (mul_comm b a)) ≪≫ (hx.tensor_iso a b).some.symm
    have t (v w : Klein) := Lineator.successive_tensor e g h (hj h v w)
      ((hj g (rotate h v) (rotate h w)).of_iso (rot h v).some (rot h w).some)
    rw [div_mul_div_comm]
    exact (Lineator.direct_tensor e g h (hj (g*h) b a)).ratio
      (Lineator.direct_tensor e g h (hj (g*h) a b)) (t b a) (t a b) (inv b) (inv a) exchange
  exact Classical.skolem.mp fun g =>
    hx.monoidal_of_symmetric ℂ (e g) (hj g) (c g) (symmetric g)

end CatLib.RankFour.RepA4
