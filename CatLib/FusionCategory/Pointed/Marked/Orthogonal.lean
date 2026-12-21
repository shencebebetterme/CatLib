/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:17:47 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Marked.Recognition
public import CatLib.FusionCategory.Witt.Product
public import CatLib.FusionCategory.Witt.Uniqueness

/-! # The self-crossing form of a Deligne product -/
@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
  {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
  [BraidedFusionCategory k C] [BraidedFusionCategory k D]

theorem raw_product (x y : (Skeleton C)ˣ) (h : Centralizes (rep x) (rep y)) :
    raw k C (x*y) = raw k C x * raw k C y := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let t := split_of_isAlgClosed C k
  have eq : monodromy t y x = 1 := by
    let := ((invertible y).tensor (invertible x)).simple
    have ne : 𝟙 (rep y ⊗ rep x) ≠ 0 :=
      fun z => Simple.not_isZero _ ((Limits.IsZero.iff_id_eq_zero _).mpr z)
    exact Units.ext (smul_left_injective k ne
      ((monodromy_spec t y x).symm.trans (h.symm.trans (one_smul k _).symm)))
  exact (self_mul t x y).trans (by rw [eq,mul_one]; rfl)

variable {G H : Type u} [CommGroup G] [CommGroup H] [Finite G] [Finite H]
    (q : PreMetricForm k G) (r : PreMetricForm k H)

omit [IsAlgClosed k] in
theorem polar_prod (x y : G × H) :
    polarization (fun a : G × H => q.q a.1 * r.q a.2) x y =
      polarization q.q x.1 y.1 * polarization r.q x.2 y.2 := by
  simp only [polarization,Prod.fst_mul,Prod.snd_mul]
  rw [div_mul_div_comm,mul_mul_mul_comm (q.q x.1) (r.q x.2)]

def orthogonal : PreMetricForm k (G × H) where
  q a := q.q a.1 * r.q a.2
  inv a := by simp [q.inv,r.inv]
  polar_mul x y z := by
    rw [polar_prod,polar_prod,polar_prod,Prod.fst_mul,Prod.snd_mul,q.polar_mul,r.polar_mul,
      mul_mul_mul_comm]

omit [IsAlgClosed k] in
theorem orthogonal_metric (m : q.IsMetric) (n : r.IsMetric) : (orthogonal q r).IsMetric := by
  intro x h
  have e (y : G × H) :
      polarization q.q x.1 y.1 * polarization r.q x.2 y.2 = 1 :=
    (polar_prod q r x y).symm.trans (h y)
  exact Prod.ext (m x.1 fun a => by simpa [polarization,r.q_one] using e (a,1))
    (n x.2 fun b => by simpa [polarization,q.q_one] using e (1,b))

end CatLib.PointedBraiding

namespace CatLib.Witt.Product
universe u
open CategoryTheory MonoidalCategory PointedBraiding
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z : Model k}
  (p : Product X Y Z)

def pairMap : (Skeleton X.C)ˣ × (Skeleton Y.C)ˣ →* (Skeleton Z.C)ˣ :=
  MonoidHom.mk' (fun a => Units.map (Skeleton.monoidHom p.F) a.1 *
    Units.map (Skeleton.monoidHom p.G) a.2)
    (fun a b => by rw [Prod.fst_mul,Prod.snd_mul,map_mul,map_mul,mul_mul_mul_comm])

theorem pairValue (x : (Skeleton X.C)ˣ) (y : (Skeleton Y.C)ˣ) :
    raw k Z.C (p.pairMap (x,y)) = raw k X.C x * raw k Y.C y := by
  have h := (p.centralizer _).mp (p.G.obj_mem_essImage (rep y)) (rep x)
  have e : rep (Units.map (Skeleton.monoidHom p.F) x) ≅ p.F.obj (rep x) :=
    fromSkeletonToSkeletonIso _
  have d : rep (Units.map (Skeleton.monoidHom p.G) y) ≅ p.G.obj (rep y) :=
    fromSkeletonToSkeletonIso _
  exact (raw_product _ _ ((h.of_mono_right d.hom).symm.of_mono_right e.hom).symm).trans
    (congrArg₂ (· * ·) (raw_map p.F x) (raw_map p.G y))

end CatLib.Witt.Product
