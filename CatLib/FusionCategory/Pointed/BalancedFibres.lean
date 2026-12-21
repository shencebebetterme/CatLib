/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 12:53:39 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.SubgroupActions
public import CatLib.FusionCategory.Pointed.BimoduleInvertible
public import CatLib.TensorCategory.Module.BimoduleBaseChange
public import CatLib.GroupTheory.Naidu.CorrectedProduct

/-! # Homogeneous vectors in balanced products of subgroup bimodules -/

@[expose] public section
noncomputable section
namespace CatLib.GelakiNaidu
open CategoryTheory MonoidalCategory Limits GradedVec
open GroupTheoreticalCategory TwistedGradedVec TwistedGradedVec.SubgroupDatum
open Subgroup
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
    {hω : IsAssociatorCocycle ω} {P : SubgroupDatum hω}
local notation "T" => TwistedGradedVec ω hω
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "D" => Bimod P.alg P.alg
local notation "N" => normalizer (P.H : Set G)
local notation "Ω" => (fun a b c => (ω a b c)⁻¹)

variable (M Q : Bimod P.alg P.alg) {a b c d t : G}

/-- Tensor two homogeneous vectors and pass to the balanced quotient. -/
def pair (p : a*b = t) (v : fiber M a) (w : fiber Q b) : fiber (M.tensorBimod Q) t :=
  (Bimodule.tensorProjection M Q).hom.app ⟨t⟩ (pureTensor M.X.obj Q.X.obj p v w)

theorem pair_left (h : P.H) (p : h.val*a = c) (q : c*b = t)
    (r : a*b = d) (s : h.val*d = t) (v : fiber M a) (w : fiber Q b) :
    pair M Q q (left M h p v) w =
      (ω h a b : k) • left (M.tensorBimod Q) h s (pair M Q r v w) := by
  have e : M.actLeft ▷ Q.X ≫ Bimodule.tensorProjection M Q =
      (α_ P.alg.X M.X Q.X).hom ≫ P.alg.X ◁ Bimodule.tensorProjection M Q ≫
        (M.tensorBimod Q).actLeft := by
    rw [Bimodule.tensorProjection_left,Iso.hom_inv_id_assoc]
  exact evaluate_assoc _ _ _ _ e p q r s (P.basis h) v w

theorem pair_right (h : P.H) (p : a*b = c) (q : c*h.val = t)
    (r : b*h.val = d) (s : a*d = t) (v : fiber M a) (w : fiber Q b) :
    right (M.tensorBimod Q) h q (pair M Q p v w) =
      (ω a b h : k) • pair M Q s v (right Q h r w) :=
  evaluate_assoc _ _ _ _ (Bimodule.tensorProjection_right M Q) p q r s v w (P.basis h)

theorem pair_balance (h : P.H) (p : a*h.val = c) (q : c*b = t)
    (r : h.val*b = d) (s : a*d = t) (v : fiber M a) (w : fiber Q b) :
    pair M Q q (right M h p v) w =
      (ω a h b : k) • pair M Q s v (left Q h r w) := by
  have e : M.actRight ▷ Q.X ≫ Bimodule.tensorProjection M Q =
      (α_ M.X P.alg.X Q.X).hom ≫ M.X ◁ Q.actLeft ≫ Bimodule.tensorProjection M Q := by
    rw [← Category.assoc]
    exact coequalizer.condition _ _
  exact evaluate_assoc _ _ _ _ e p q r s v (P.basis h) w

theorem pair_smul_left (p : a*b = t) (v : fiber M a) (w : fiber Q b) (r : k) :
    pair M Q p (r • v) w = r • pair M Q p v w := by
  unfold pair
  erw [pureTensor_smul_left,map_smul]

theorem pair_smul_right (p : a*b = t) (v : fiber M a) (w : fiber Q b) (r : k) :
    pair M Q p v (r • w) = r • pair M Q p v w := by
  unfold pair
  erw [pureTensor_smul_right,map_smul]

end CatLib.GelakiNaidu
