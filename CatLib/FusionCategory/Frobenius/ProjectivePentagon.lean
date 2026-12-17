/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:48:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FourNonscalar
public import CatLib.FusionCategory.Frobenius.ScalarPentagon

/-! # Five possible projective actions for a scalar proper interval -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.FourStrands
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals RankOneUpdate
  Constituent OrderedCover Hexagon Pentagon
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
local notation "M" => End ℂ V

def Shapes (a b c d e : G) : Prop :=
  (a = 1 ∧ e = 1 ∧ d = b) ∨
  (a = 1 ∧ b = 1 ∧ c = e) ∨
  (b = 1 ∧ c = 1 ∧ d = a) ∨
  (c = 1 ∧ d = 1 ∧ e = b) ∨
  (d = 1 ∧ e = 1 ∧ a = c)

def project : Mˣ →* (End ℂ M)ˣ :=
  let r : Representation ℂ Mˣ V := Units.coeHom M
  (r.linHom r).toHomUnits

theorem project_one {X : Mˣ} (h : Scalar X.val) : project X = 1 := by
  apply Units.ext
  apply LinearMap.ext
  intro f
  change X.val * (f * (X⁻¹).val) = f
  obtain ⟨z,e⟩ := h
  have t : Commute X.val f := e.symm ▸ (Commute.one_left f).smul_left z
  rw [← mul_assoc,t.eq,mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]

theorem project_eq {X Y : Mˣ} (h : Scalar (X*Y⁻¹).val) : project X = project Y := by
  apply mul_inv_eq_one.mp
  rw [← map_inv,← map_mul]
  exact project_one h

variable [FiniteDimensional ℂ V]

theorem shapes_of_diagram (p : Diagram Mˣ)
    (h : SimpleFive p.a.val p.b.val p.c.val p.d.val p.e.val) (dim : finrank ℂ V = 3)
    (sc : Scalar p.a.val ∨ Scalar p.b.val ∨ Scalar p.c.val ∨ Scalar p.d.val ∨ Scalar p.e.val) :
    Shapes (project p.a) (project p.b) (project p.c) (project p.d) (project p.e) := by
  have step (u : Diagram Mˣ) (s : SimpleFive u.a.val u.b.val u.c.val u.d.val u.e.val)
      (a : Scalar u.a.val) : project u.a = 1 ∧
      ((project u.b = 1 ∧ project u.c = project u.e) ∨
       (project u.e = 1 ∧ project u.d = project u.b)) :=
    ⟨project_one a,(split_diagram u s dim a).imp (And.imp project_one project_eq)
      (And.imp project_one project_eq)⟩
  unfold Shapes
  rcases sc with a|b|c|d|e
  · have := step p h a
    grind only
  · have := step p.rot h.rot b
    simp only [Diagram.rot] at this
    grind only
  · have := step p.rot.rot h.rot.rot c
    simp only [Diagram.rot] at this
    grind only
  · have := step p.rot.rot.rot h.rot.rot.rot d
    simp only [Diagram.rot] at this
    grind only
  have := step p.rot.rot.rot.rot h.rot.rot.rot.rot e
  simp only [Diagram.rot] at this
  grind only

variable {I : Type*} {w : Fin 4 → I} (ρ : Representation ℂ (stabilizer w) V)
local notation "T" => (fun i j => ρ.toHomUnits (Hexagon.loop w i j))

def diagonal : Diagram Mˣ :=
  let h := Hexagon.five ρ.toHomUnits (i := 0) (j := 1) (k := 2) (l := 3) (m := 4)
    (by decide) (by decide) (by decide) (by decide) le_rfl
  let ce : Commute (T 2 4) (T 1 4) :=
    (apart ρ.toHomUnits (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  let da : Commute (T 0 3) (T 0 2) :=
    apart ρ.toHomUnits (by decide) (by decide) (by decide) (by decide) (by decide)
  ⟨T 0 2,T 1 3,T 2 4,T 0 3,T 1 4,h.ac,h.db.symm,ce,da,h.be.symm,
    Diagram.relation h.db.symm ce da h.rel⟩

abbrev adjoint (g : stabilizer w) := (ρ.linHom ρ).toHomUnits g

local notation "F" => (fun i j => adjoint ρ (Hexagon.loop w i j))

theorem shapes (irr : (ordered ρ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (dim : finrank ℂ V = 3) (sc : ProperScalar ρ) :
    Shapes (F 0 2) (F 1 3) (F 2 4) (F 0 3) (F 1 4) := by
  let := Module.nontrivial_of_finrank_pos (show 0 < finrank ℂ V by omega)
  apply shapes_of_diagram (diagonal ρ) (five ρ irr q) dim
  obtain ⟨i,j,h,k,l,e⟩ := sc
  change Scalar (ρ (Hexagon.loop w 0 2)) ∨ Scalar (ρ (Hexagon.loop w 1 3)) ∨
    Scalar (ρ (Hexagon.loop w 2 4)) ∨ Scalar (ρ (Hexagon.loop w 0 3)) ∨ Scalar (ρ (Hexagon.loop w 1 4))
  rcases (by omega : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨
      (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 4)) with h|h|h|h|h <;> rw [h.1,h.2] at e <;> tauto

end CatLib.Frobenius.External.FourStrands
