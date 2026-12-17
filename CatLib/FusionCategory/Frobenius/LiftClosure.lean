/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:08:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntegralPresentation

/-! # Closure of the arrows admitting integral lifts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.IntegralPresentation
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Limits
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type*} [Field k] {D E : Type*} [Category* D] [Category* E]
    [FusionCategory k D] [FusionCategory k E] {Word : E → Prop} {s : WordMoves Word}
    {F : D ⥤ E} [F.Monoidal] {p : PivotalStructure D} {w : AbsoluteValue k ℝ≥0}
    (n : SourceNorm p w) (a : IntegralPresentation F s n.r)
    {X Y Z U : E}

def Liftable (f : X ⟶ Y) : Prop :=
  ∃ (hx : Word X) (hy : Word Y) (g : a.src hx ⟶ a.src hy),
    n.r g ≤ 1 ∧ F.map g = (a.iso hx).hom ≫ f ≫ (a.iso hy).inv

theorem of_good (hx : Word X) (hy : Word Y) {f : X ⟶ Y} (hf : s.good f) :
    Liftable n a f := ⟨hx,hy,a.lift hx hy f hf⟩

theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Liftable n a f) (hg : Liftable n a g) :
    Liftable n a (f ≫ g) := by
  obtain ⟨hx,hy,u,hu,eu⟩ := hf
  obtain ⟨_,hz,v,hv,ev⟩ := hg
  refine ⟨hx,hz,u ≫ v,(n.comp_le _ _).trans (mul_le_one' hu hv),?_⟩
  rw [F.map_comp,eu,ev]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]

theorem prod {f : X ⟶ Y} {g : Z ⟶ U} (hf : Liftable n a f) (hg : Liftable n a g) :
    Liftable n a (f ⊗ₘ g) := by
  obtain ⟨hx,hy,u,hu,eu⟩ := hf
  obtain ⟨hz,ht,v,hv,ev⟩ := hg
  refine ⟨s.tensor hx hz,s.tensor hy ht,(a.join hx hz).hom ≫ (u ⊗ₘ v) ≫ (a.join hy ht).inv,
    (n.comp_le _ _).trans (mul_le_one' (a.join_hom _ _)
      ((n.comp_le _ _).trans (mul_le_one' ((n.tensor_le _ _).trans (mul_le_one' hu hv))
        (a.join_inv _ _)))),?_⟩
  apply (cancel_mono (F.map (a.join hy ht).hom)).mp
  rw [← F.map_comp,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    F.map_comp,a.map_join,a.map_join,Category.assoc,Category.assoc,
    ← μ_natural,eu,ev]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc,
    Iso.inv_hom_id_assoc]

def closure : WordMoves Word where
  good {_ _} := Liftable n a
  unit := s.unit
  tensor := s.tensor
  dual := s.dual
  id hx := of_good n a hx hx (s.id hx)
  comp := comp n a
  prod := prod n a
  assoc hx hy hz :=
    ⟨of_good n a (s.tensor (s.tensor hx hy) hz) (s.tensor hx (s.tensor hy hz)) (s.assoc hx hy hz).1,
     of_good n a (s.tensor hx (s.tensor hy hz)) (s.tensor (s.tensor hx hy) hz) (s.assoc hx hy hz).2⟩
  pair hx hy :=
    ⟨of_good n a (s.dual (s.tensor hx hy)) (s.tensor (s.dual hy) (s.dual hx)) (s.pair hx hy).1,
     of_good n a (s.tensor (s.dual hy) (s.dual hx)) (s.dual (s.tensor hx hy)) (s.pair hx hy).2⟩
  cross hx := by
    obtain ⟨c,hc⟩ := s.cross hx
    exact ⟨c,fun {_} hy =>
      ⟨of_good n a (s.tensor hx hy) (s.tensor hy hx) (hc hy).1,
        of_good n a (s.tensor hy hx) (s.tensor hx hy) (hc hy).2⟩⟩

def close : IntegralPresentation F (closure n a) n.r where
  src := a.src
  iso := a.iso
  join := a.join
  join_hom := a.join_hom
  join_inv := a.join_inv
  map_join := a.map_join
  lift := by
    rintro X Y hx hy f ⟨_,_,g,hg,he⟩
    exact ⟨g,hg,he⟩

end CatLib.Frobenius.IntegralPresentation
