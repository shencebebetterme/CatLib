/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:34:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StructuralArrows

/-! # Passing from fixed structural maps to the reference vertices

On a unit input we use the unitor and simplicity. For a vacuum
vertex it suffices that a fixed nonzero multiple is bounded.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open Module Matrix VertexGauge
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k] [IsAlgClosed k] (P : N.RigidForm k)

open FusionTree TreeFrame
attribute [local instance] RigidForm.fusion

attribute [local instance] line_simple
open Semisimple Filter FusionCenter
attribute [local instance] RigidForm.rigid

variable {J : Type} (B : J → BraidedCategory P.Space)
open Reynolds
variable (cup cap : I → kˣ)
variable {d : FusionTree I × FusionTree I → ℕ} (w : AbsoluteValue k ℝ≥0)
    (l : ℕ → Lattice k P.line d)

def ArrowBounds := ∀ s, let f := structuralArrows P B cup cap s
  Bounded (fun n => (l n).sizes w) f.src f.tgt (fun _ => f.hom)

omit [IsAlgClosed k] in
theorem scale_bound {x y : FusionTree I} {f : x.obj P.line ⟶ y.obj P.line}
    (a : k) (h : Bounded (fun n => (l n).sizes w) x y (fun _ => f)) :
    Bounded (fun n => (l n).sizes w) x y (fun _ => a • f) := by
  obtain ⟨D,hD⟩ := h
  refine ⟨w a * D,hD.mono fun n hn => ?_⟩
  change basisSize w (l n x y) (a • f) ≤ _
  rw [basisSize.smul]
  exact mul_le_mul_right hn _

omit [IsAlgClosed k] in
theorem unscale_bound {x y : FusionTree I} {f : x.obj P.line ⟶ y.obj P.line}
    (a : kˣ) (h : Bounded (fun n => (l n).sizes w) x y (fun _ => a.val • f)) :
    Bounded (fun n => (l n).sizes w) x y (fun _ => f) := by
  have hh := scale_bound P w l a.val⁻¹ h
  simp only [inv_smul_smul₀ a.ne_zero] at hh
  exact hh

theorem iso_bounds (x : FusionTree I) (t : I) (e : x.obj P.line ≅ P.line t)
    (h : Bounded (fun n => (l n).sizes w) x (leaf t) (fun _ => e.hom))
    (hi : Bounded (fun n => (l n).sizes w) (leaf t) x (fun _ => e.inv))
    (f : P.line t ⟶ x.obj P.line) (g : x.obj P.line ⟶ P.line t) :
    Bounded (fun n => (l n).sizes w) (leaf t) x (fun _ => f) ∧
    Bounded (fun n => (l n).sizes w) x (leaf t) (fun _ => g) := by
  constructor
  · have eq : simpleScalar k (P.line t) (f ≫ e.hom) • e.inv = f := by
      rw [← Category.id_comp e.inv,← Linear.smul_comp,simpleScalar_smul_id,Category.assoc,
        Iso.hom_inv_id,Category.comp_id]
    simpa only [eq] using scale_bound P w l (simpleScalar k (P.line t) (f ≫ e.hom)) hi
  · have eq : simpleScalar k (P.line t) (e.inv ≫ g) • e.hom = g := by
      rw [← Category.comp_id e.hom,← Linear.comp_smul,simpleScalar_smul_id,Iso.hom_inv_id_assoc]
    simpa only [eq] using scale_bound P w l (simpleScalar k (P.line t) (e.inv ≫ g)) h

variable (h : ArrowBounds P B cup cap w l)
include h

theorem unit_bounds :
    UnitBounds (k := k) (L := P.line) (v := Active N) N.unit (reference P)
      (fun n => (l n).sizes w) := by
  intro i j hij t z
  rcases hij with rfl | rfl
  · have ht : j = t := (of_decide_eq_true (N.unit_left j t z.val ▸ z.property)).1
    subst t
    exact iso_bounds P w l (pairWord N.unit j) j (λ_ (P.line j))
      (h (.left (leaf j))) (h (.leftInv (leaf j))) _ _
  · have ht : i = t := (of_decide_eq_true (N.unit_right i t z.val ▸ z.property)).1
    subst t
    exact iso_bounds P w l (pairWord i N.unit) i (ρ_ (P.line i))
      (h (.right (leaf i))) (h (.rightInv (leaf i))) _ _

theorem vacuum_bounds : VacuumBounds P (fun n => (l n).sizes w) :=
  fun a => ⟨unscale_bound P w l (cup a) (h (.cup a)),unscale_bound P w l (cap a) (h (.cap a))⟩

end CatLib.Frobenius.BraidCoordinates
