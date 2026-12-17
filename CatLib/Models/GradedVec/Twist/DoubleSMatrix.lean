/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:16:35 +08:00
-/
module

public import CatLib.Models.GradedVec.ConvolutionTrace
public import CatLib.Models.GradedVec.Twist.DoubleTrace

/-! # The commuting-pair formula for the twisted-double S-matrix

With the right-module convention the positive Hopf link has summands
tr(r_b|V_a) tr(r_a|W_b). Noncommuting pairs give off-diagonal blocks
of the monodromy. Normalizing by the global dimension of Vec_G^ω divides
this sum by |G|.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec FusionCenter
open scoped Classical TensorProduct
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ} {h : IsAssociatorCocycle ω}
  (X Y : Center (TwistedGradedVec ω h))
local notation "V" => ObjectProperty.FullSubcategory.obj (Sigma.fst X)
local notation "W" => ObjectProperty.FullSubcategory.obj (Sigma.fst Y)

/-- The character χ_X(a,b) is tr(r_b : X_a → X_a) for ab = ba, and zero otherwise. -/
def fluxCharacter (a b : G) : k :=
  if p : a*b=b*a then LinearMap.trace k _ (centralTransport X b p).toLinearMap else 0

/-- The monodromy endomorphism on the fibre of total degree g. -/
def monodromyFiber (g : G) : Module.End k (((V) ⊗ (W)).obj ⟨g⟩) :=
  ((doubleBraiding X Y).hom.f.hom.app ⟨g⟩).hom

/-- Two crossings send (a,b) to (c,d) with ab = bc = cd. -/
theorem monodromy_pure {a b c d g : G} (p : a*b=g) (q : a*b=b*c) (r : b*c=c*d)
    (v : (V).obj ⟨a⟩) (w : (W).obj ⟨b⟩) :
    monodromyFiber X Y g (pureTensor V W p v w) =
      pureTensor V W (r.symm.trans (q.symm.trans p))
        (centralTransport X b q v) (centralTransport Y c r w) := by
  change (Y.2.β X.1).hom.hom.app ⟨g⟩
    ((X.2.β Y.1).hom.hom.app ⟨g⟩ (pureTensor V W p v w)) = _
  rw [centralTransport_pure X Y.1 q p, centralTransport_pure Y X.1 r]

/-- The trace on the (a,b)-block is χ_X(a,b) χ_Y(b,a). The block itself is
zero when b⁻¹ab ≠ a and a tensor product of the two transports otherwise. -/
theorem trace_monodromy_block {a b g : G} (p : a*b=g) :
    LinearMap.trace k _ (convolutionBlock V W p (monodromyFiber X Y g)) =
      fluxCharacter X a b * fluxCharacter Y b a := by
  by_cases q : a*b=b*a
  · have e : convolutionBlock V W p (monodromyFiber X Y g) =
        TensorProduct.map (centralTransport X b q).toLinearMap
          (centralTransport Y a q.symm).toLinearMap := by
      apply TensorProduct.ext'
      intro v w
      change convolutionπ V W p (monodromyFiber X Y g (pureTensor V W p v w)) = _
      rw [monodromy_pure X Y p q q.symm, convolutionπ_pure, TensorProduct.map_tmul]
      rfl
    rw [e, LinearMap.trace_tensorProduct', fluxCharacter, dite_eq_left q,
      fluxCharacter, dite_eq_left q.symm]
  · have e : convolutionBlock V W p (monodromyFiber X Y g) = 0 := by
      apply TensorProduct.ext'
      intro v w
      let c := rightConjugation b a
      have t : a*b=b*c := ConjugationAction.target_eq a b
      have ne : c ≠ a := fun eq => q (t.trans (congrArg (b * ·) eq))
      change convolutionπ V W p (monodromyFiber X Y g (pureTensor V W p v w)) = 0
      rw [monodromy_pure X Y p t (ConjugationAction.target_eq b c), convolutionπ_pure_of_ne V W _ _ ne]
    rw [e, map_zero, fluxCharacter, dite_eq_right q, zero_mul]

section Complex
attribute [local instance] centerRigid fusionCategory_center
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ} (h : IsAssociatorCocycle ω)

/-- The positive Hopf-link trace of any two central objects is the sum
∑_{ab=ba} χ_X(a,b) χ_Y(b,a). -/
theorem hopfLink_eq_sum (X Y : Center (TwistedGradedVec ω h)) :
    ribbonTrace ℂ (centerRibbon h) (X ⊗ Y) (doubleBraiding X Y).hom =
      ∑ a : G, ∑ b : G, fluxCharacter X a b * fluxCharacter Y b a := by
  rw [centerTrace_eq_totalTrace]
  let A := X.1.obj
  let B := Y.1.obj
  let (a : G) : Module.Finite ℂ (A.obj ⟨a⟩) := X.1.property.2 a
  let (b : G) : Module.Finite ℂ (B.obj ⟨b⟩) := Y.1.property.2 b
  let (g : G) : Module.Finite ℂ ((A ⊗ B).obj ⟨g⟩) := (X ⊗ Y).1.property.2 g
  change ∑ g : G, LinearMap.trace ℂ _ (monodromyFiber X Y g) = _
  calc
    _ = ∑ g : G, ∑ a : G, fluxCharacter X a (a⁻¹*g) * fluxCharacter Y (a⁻¹*g) a := by
      apply Finset.sum_congr rfl
      intro g _
      rw [trace_convolution A B g]
      exact Finset.sum_congr rfl fun a _ => trace_monodromy_block X Y (mul_inv_cancel_left a g)
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ =>
        Equiv.sum_comp (Equiv.mulLeft a⁻¹) (fun b => fluxCharacter X a b * fluxCharacter Y b a)

/-- The categorical S-matrix before normalization, in the convention of CatLib. -/
theorem sMatrix_eq_sum (i j : SimpleClass (Center (TwistedGradedVec ω h))) :
    (centerRibbon h).sMatrix ℂ i j =
      ∑ a : G, ∑ b : G, fluxCharacter i.rep a b * fluxCharacter j.rep b a :=
  hopfLink_eq_sum h i.rep j.rep

/-- In normalized modular data each commuting-pair contribution has weight 1/|G|. -/
theorem normalizedS_eq_sum [Fintype (SimpleClass (TwistedGradedVec ω h))]
    (i j : SimpleClass (Center (TwistedGradedVec ω h))) :
    centerNormalizedS (normalizedPivot h) (centerRibbon h) i j =
      (∑ a : G, ∑ b : G, fluxCharacter i.rep a b * fluxCharacter j.rep b a) / Fintype.card G := by
  simp only [centerNormalizedS, Matrix.of_apply, sMatrix_eq_sum, normalizedPivot_simple, one_pow,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_congr (degreeClasses h).symm]

end Complex
end CatLib.TwistedGradedVec
