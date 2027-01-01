/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:12:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.TameDeck
public import CatLib.FusionCategory.Frobenius.MarkedInertia.ScaleData
public import CatLib.FusionCategory.Frobenius.RegularEvaluations

/-! # Specializing normalized ratios along a curve
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open ColoredBraid Sphere ColoredCoordinates
open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l K : Type} [Field l] [Finite l] [Field K]
    [Algebra (AlgebraicClosure l) K] (M : Detectors.Frame (colorConstants w l) K)
    (Y : RootFrame (colorExtension w l))

local notation "𝕜" => AlgebraicClosure l

open Detectors Axis IsLocalRing
variable {M Y} {p : ℕ} {E : Type} [Field E] {U : ValuationSubring E}
    {u : (colorExtension w l).S →+* E} (r : LocalPoint M.j u p)
    {hn : (n:AlgebraicClosure l) ≠ 0} {i : Choice (Form n)}
    {Z : Set (Form n)} {c : Form n → AlgebraicClosure l}

local notation "ρ" => u.comp (Constants.i (colorConstants w l))
local notation "ζ" => u ∘ Y.root
local notation "α" => units (M.independent Y) hn

def pointEval : PartialMap K E := ⟨r.A,r.value⟩

theorem point_base (s) :
    M.j s ∈ (pointEval r).dom ∧ (pointEval r).val (M.j s) = u s :=
  ⟨r.contains s,((pointEval r).on_mem (r.contains s)).trans (r.at_base _)⟩

theorem point_scalar (b : 𝕜) :
    algebraMap 𝕜 K b ∈ (pointEval r).dom ∧ (pointEval r).val (algebraMap 𝕜 K b) = ρ b := by
  rw [← M.constant]
  exact point_base r _

theorem point_form (d) :
    (α d).val ∈ (pointEval r).dom ∧ (pointEval r).val (α d).val = form (ζ) d := by
  have e := point_base r (form Y.root d)
  rw [form_map,form_map] at e
  exact e

theorem point_inverse {d} (ne : form (ζ) d ≠ 0) : (α d).val⁻¹ ∈ (pointEval r).dom := by
  have e : u (form Y.root d) ≠ 0 := (form_map u Y.root d).symm ▸ ne
  have q := r.inverse _ e
  rw [form_map] at q
  exact q

theorem point_ratio (d b) (nz : form (ζ) b ≠ 0) :
    (α d / α b).val ∈ (pointEval r).dom ∧
      (pointEval r).val (α d / α b).val = form (ζ) d / form (ζ) b := by
  let f := pointEval r
  obtain ⟨a,e⟩ := point_form (Y := Y) (hn := hn) r d
  obtain ⟨u,v⟩ := point_form (Y := Y) (hn := hn) r b
  have m := point_inverse (Y := Y) (hn := hn) r nz
  rw [Units.val_div_eq_div_val,div_eq_mul_inv]
  exact ⟨f.dom.mul_mem a m,by rw [f.mul a m,f.inv u m,e,v,div_eq_mul_inv]⟩

theorem on_chart (D : Scaled (residueConstants ρ U) (ζ) Z c) (o : Priority Z i) :
    charts (weight α) (⊤ : IntermediateField 𝕜 K) i ≤ (pointEval r).regular U := by
  have t : ring 𝕜 (weight α) i ≤ (pointEval r).regular U := by
    rw [ring,affine_eq]
    apply generates
    · intro b
      obtain ⟨m,v⟩ := point_scalar r b
      exact PartialMap.mem_regular.mpr ⟨m,v.symm ▸ (reads_constant _ U b).mem⟩
    intro s b m
    obtain ⟨a,v⟩ := point_ratio (Y := Y) (hn := hn) r (i s).val b (D.forms b)
    exact PartialMap.mem_regular.mpr ⟨a,v.symm ▸ (D.ratio _ b (o _ _ m)).mem⟩
  exact fun x h => PartialMap.full_regular (f := pointEval r) r.closed x (integral_le t h.2)

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
