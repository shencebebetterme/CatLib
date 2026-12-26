/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:48:02 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Trace

/-! # The zested S and T matrices, equation (3.4) -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {B : SuperWitt.Model ℂ} {X : Witt.Model ℂ} (i : LinearBraidedEmbedding ℂ B.C X.C)
variable (h : SuperWitt.IsMinimalExtension B X i)
local notation "H" => isFermion i
local notation "F" => includePiece (H) X.nd
local notation "L" => labels (H) X.nd
variable {r : RibbonStructure X.C} {s : RibbonStructure (model i).C}
variable (pr : PositiveRibbon r) (ps : PositiveRibbon s)

variable (j k : SimpleClass X.C)
local notation "A" => label (H)

def comparison : ((L) j).rep ⊗ ((L) k).rep ≅ (F).obj ((A) j ⊗ (A) k) :=
  (repIso (H) X.nd j ⊗ᵢ repIso (H) X.nd k) ≪≫ Functor.Monoidal.μIso (F) _ _

@[reassoc] theorem intertwine :
    (comparison i j k).hom ≫ (F).map (β_ ((A) j) ((A) k)).hom =
      (β_ ((L) j).rep ((L) k).rep).hom ≫ (comparison i k j).hom := by
  simp only [comparison,Iso.trans_hom,tensorIso_hom,Functor.Monoidal.μIso_hom,Category.assoc,
    Functor.LaxBraided.braided,braiding_naturality_assoc]

def factor (a b : Bool) : ℂ := if a && b then phase else 1

include h pr ps

theorem compare_trace (u : ((L) j).rep ⊗ ((L) k).rep ⟶ ((L) j).rep ⊗ ((L) k).rep)
    (v : (A) j ⊗ (A) k ⟶ (A) j ⊗ (A) k)
    (e : (comparison i j k).hom ≫ (F).map v = u ≫ (comparison i j k).hom) :
    ribbonTrace ℂ s _ u = ribbonTrace ℂ r _ (Piece.hom v) := by
  rw [← trace i h pr ps]
  have m := s.trace_conjugate (comparison i j k) u
  rw [← e,Iso.inv_hom_id_assoc] at m
  exact congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := (model i).C)).symm m.symm

omit h ps in
theorem trace_crossing (Y : Piece (isFermion i)) :
    ribbonTrace ℂ r _ (Piece.hom (β_ Y Y).hom) =
      factor Y.odd Y.odd * ribbonTrace ℂ r _ (β_ Y.obj Y.obj).hom := by
  obtain ⟨a,Y,p⟩ := Y
  cases a
  · exact (one_mul _).symm
  change ribbonTrace ℂ r _ ((phase : ℂ) • (fermion i ◁ (β_ Y Y).hom)) = _
  rw [map_smul,trace_line i pr]
  rfl

omit h ps in
theorem trace_double (Y Z : Piece (isFermion i)) :
    ribbonTrace ℂ r _ (Piece.hom (doubleBraiding Y Z).hom) =
      (if Y.odd && Z.odd then Complex.I else 1) *
        ribbonTrace ℂ r _ (doubleBraiding Y.obj Z.obj).hom := by
  obtain ⟨a,Y,p⟩ := Y
  obtain ⟨b,Z,q⟩ := Z
  cases a <;> cases b
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  change ribbonTrace ℂ r _ (((phase : ℂ) • (fermion i ◁ (β_ Y Z).hom)) ≫
    ((phase : ℂ) • (fermion i ◁ (β_ Z Y).hom))) = _
  rw [Linear.smul_comp,Linear.comp_smul,smul_smul,phase_sq,← whiskerLeft_comp,map_smul,
    trace_line i pr]
  rfl

theorem s_matrix :
    s.sMatrix ℂ ((L) j) ((L) k) = (if ((A) j).odd && ((A) k).odd then Complex.I else 1) *
      r.sMatrix ℂ j k := by
  rw [s.sMatrix_apply ℂ, r.sMatrix_apply ℂ]
  refine (compare_trace i h pr ps j k (doubleBraiding _ _).hom
    (doubleBraiding _ _).hom ?_).trans (trace_double i pr _ _)
  simp only [doubleBraiding,Iso.trans_hom,Functor.map_comp,Category.assoc,
    intertwine_assoc,intertwine]

theorem t_matrix :
    twistScalar ℂ s ((L) j) = factor ((A) j).odd ((A) j).odd * twistScalar ℂ r j := by
  have m := (compare_trace i h pr ps j j _ _ (intertwine i j j)).trans (trace_crossing i pr _)
  change ribbonTrace ℂ s _ (β_ ((L) j).rep ((L) j).rep).hom =
    _ * ribbonTrace ℂ r _ (β_ j.rep j.rep).hom at m
  rw [ribbonTrace_self_braiding,ribbonTrace_self_braiding] at m
  change _ * ribbonSimpleDimension s ((L) j) = _ * (_ * ribbonSimpleDimension r j) at m
  rw [ps,pr,fp i h,← mul_assoc] at m
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (fusionFPDim_rep_pos ℂ j).ne') m

end CatLib.Fermionic.Zest
