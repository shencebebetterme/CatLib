/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:59:27 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Recognition
public import CatLib.FusionCategory.Braid.Tower.UnitProjection

/-! # Braided recognition with a tensor unit in degree three

For example, a non-self-dual Hecke generator of type A₂ has no unit
summand in its square. An isolated unit in the cube suffices when the
sixth power contains all simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory FusionCenter TensorLink
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
    {D : Type*} [Category.{0} D] [BraidedFusionCategory ℂ D]
    {x : SimpleClass C} {y : SimpleClass D} {p : Parameters} {σ : Shape}
    {s : Skein p x.rep σ} {t : Skein p y.rep σ}

theorem Skein.scalar (s : Skein p x.rep σ) :
    s.ribbon.θ.hom.app x.rep = p.twist • 𝟙 x.rep := by
  have a := s.twist
  rw [ribbonTrace_self_braiding,← ribbonTrace_id_eq_ribbonSimpleDimensionOver,s.dim] at a
  rw [← twistScalar_smul_id ℂ s.ribbon x,mul_right_cancel₀ s.nonzero a]

open Strands
local notation "X" => x.rep
local notation "Y" => y.rep

/-- The two skein relations and Markov traces agree. It is enough to
test coverage in degree six and the tensor unit in degree three. -/
theorem recognition_cube (l : s.Spans) (r : t.Spans)
    (u : UnitLine s.ribbon ((X ⊗ X) ⊗ X)) (v : UnitLine t.ribbon ((Y ⊗ Y) ⊗ Y))
    (ca : Covers (tower X 6)) (cb : Covers (tower Y 6)) :
    ∃ F : C ≌ D, F.functor.Linear ℂ ∧ Nonempty F.functor.Braided ∧
      Nonempty (F.functor.obj (tower X 6) ≅ tower Y 6) := by
  let a := single s.system t.system
  let b := (a.join a).join a
  have h : a.Matches (s.ribbon.θ.hom.app X) (t.ribbon.θ.hom.app Y) := by
    rw [s.scalar,t.scalar]
    exact Matches.smul (Matches.one a) _
  have c : a.Cross a := single_cross _ _
  have e : b.Cross b := Cross.left (Cross.right c.double (c.left c))
    (Cross.right (c.right c) c)
  have m : b.Matches (s.ribbon.θ.hom.app _) (t.ribbon.θ.hom.app _) :=
    Matches.twist (Matches.twist h h c c) h (c.left c) (c.right c)
  obtain ⟨i,j,z⟩ := Matches.anchored m u v
  exact recognize_on l r (b.join b) e.double (u:=unitPair i) (v:=unitPair j)
    (Anchored.projection (Anchored.double z)) ca cb

end CatLib.BraidTower
