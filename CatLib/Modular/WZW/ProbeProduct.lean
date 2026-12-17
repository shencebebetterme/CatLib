/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:06:28 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeTrace
public import CatLib.Modular.WZW.CharacterOrbit

/-! # Character probes on a product of two alcove lines

Probe values add over a decomposition into type-one modules and multiply
on tensor products. Applying symmetry of the Hopf pairing twice gives a
trace identity on the closed-alcove summands of any such decomposition.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup.Lusztig AlternatingFourier
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ}

private abbrev probeIndex (X : t.TypeOneModules k) : Fintype X.obj.Index :=
  X.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ X.obj.obj.V)

section
variable (a : Fin t.rank → ℕ) {X Y : t.TypeOneModules k}
local notation "χ" => fun d => t.probePhase k a (t.dynkinCoordinates.symm d)

/-- Weighted trace of an endomorphism, using the same phase as a probe. -/
private def probeTrace (X : t.TypeOneModules k) : (X ⟶ X) →+ ℂ :=
  letI := probeIndex X
  { toFun f := ∑ i, (χ) (X.obj.p.degree i) *
      X.obj.p.basis.repr (f.hom.val.hom.hom (X.obj.p.basis i)) i
    map_zero' := by
      change (∑ i, (χ) (X.obj.p.degree i) * X.obj.p.basis.repr 0 i) = 0
      simp
    map_add' := by
      intro f g
      change (∑ i, (χ) (X.obj.p.degree i) * X.obj.p.basis.repr
        (f.hom.val.hom.hom (X.obj.p.basis i) + g.hom.val.hom.hom (X.obj.p.basis i)) i) = _
      simp only [map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib] }

private theorem probeTrace_id (X : t.TypeOneModules k) :
    probeTrace a X (𝟙 X) = t.probeValue k X a := by
  let := probeIndex X
  rw [t.probeValue_eq]
  change (∑ i, (χ) (X.obj.p.degree i) * X.obj.p.basis.repr (X.obj.p.basis i) i) = _
  simp

private theorem probeTrace_cyclic (f : X ⟶ Y) (g : Y ⟶ X) :
    probeTrace a X (f ≫ g) = probeTrace a Y (g ≫ f) := by
  let := probeIndex X
  let := probeIndex Y
  have expand {U V : t.TypeOneModules k} (u : U ⟶ V) (v : V ⟶ U) :
      letI := probeIndex U
      letI := probeIndex V
      probeTrace a U (u ≫ v) = ∑ i, ∑ j, (χ) (U.obj.p.degree i) *
        (V.obj.p.basis.repr (u.hom.val.hom.hom (U.obj.p.basis i)) j *
          U.obj.p.basis.repr (v.hom.val.hom.hom (V.obj.p.basis j)) i) := by
    let := probeIndex U
    let := probeIndex V
    change (∑ i, (χ) (U.obj.p.degree i) * U.obj.p.basis.repr
      (v.hom.val.hom.hom (u.hom.val.hom.hom (U.obj.p.basis i))) i) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← V.obj.p.basis.sum_repr (u.hom.val.hom.hom (U.obj.p.basis i))]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul, Finset.mul_sum]
  rw [expand f g, expand g f, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : Y.obj.p.basis.repr (f.hom.val.hom.hom (X.obj.p.basis i)) j = 0
  · simp [h]
  rw [WeightModule.preserves f.hom i j h, mul_comm (Y.obj.p.basis.repr _ j)]

theorem probeValue_decomposition {n : ℕ} (V : Fin n → t.TypeOneModules k)
    (e : X ≅ ⨁ V) :
    t.probeValue k X a = ∑ j, t.probeValue k (V j) a := by
  have eq : ∑ j, (e.hom ≫ biproduct.π V j) ≫ (biproduct.ι V j ≫ e.inv) = 𝟙 X := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _) (biproduct.ι V _) e.inv]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, e.hom_inv_id]
  rw [← probeTrace_id, ← eq, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [probeTrace_cyclic, Category.assoc, e.inv_hom_id_assoc, biproduct.ι_π_self, probeTrace_id]

theorem probeValue_tensor (X Y : t.TypeOneModules k) :
    t.probeValue k (X ⊗ Y) a = t.probeValue k X a * t.probeValue k Y a := by
  let := probeIndex X
  let := probeIndex Y
  let : Fintype (X ⊗ Y).obj.Index := inferInstanceAs (Fintype (X.obj.Index × Y.obj.Index))
  rw [t.probeValue_eq, t.probeValue_eq, t.probeValue_eq]
  change (∑ p : X.obj.Index × Y.obj.Index, (χ) (X.obj.p.degree p.1 + Y.obj.p.degree p.2)) = _
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e (x y : Fin t.rank → ℤ) : t.dynkinCoordinates.symm (x + y) =
      t.dynkinCoordinates.symm x + t.dynkinCoordinates.symm y := by
    apply t.dynkinCoordinates.injective
    rw [t.coordinates_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  dsimp only
  rw [e]
  exact map_mul (weightExponential t.levelForm.form (t.shiftedLevel k) (t.shiftWeight a))
    (Multiplicative.ofAdd (t.dynkinCoordinates.symm (X.obj.p.degree i)))
    (Multiplicative.ofAdd (t.dynkinCoordinates.symm (Y.obj.p.degree j)))

end

/-- Sum the closed-alcove Hopf pairings over an actual decomposition of the
type-one product. No character formula is assumed, including for wall labels. -/
theorem closed_probe_product (hk : 1 ≤ k) (a b c : Weight t k) {n : ℕ}
    (f : Fin n → Weight t (k+1))
    (e : a.integrableModule ⊗ b.integrableModule ≅ ⨁ fun i => (f i).closedModule hk) :
    ∑ i, t.probeValue k ((f i).closedModule hk) 0 * t.probeValue k c.integrableModule (f i).val =
      t.probeValue k a.integrableModule 0 * t.probeValue k c.integrableModule a.val *
        t.probeValue k b.integrableModule c.val := by
  let x : Weight t (k+1) := ⟨a.val, Nat.le_succ_of_le a.property⟩
  have h : t.probeValue k a.integrableModule 0 * t.probeValue k c.integrableModule a.val =
      t.probeValue k c.integrableModule 0 * t.probeValue k a.integrableModule c.val :=
    closed_pairing hk x c
  simp_rw [closed_pairing hk _ c]
  rw [← Finset.mul_sum, ← probeValue_decomposition c.val _ e, probeValue_tensor, h, mul_assoc]

end CatLib.WZW.DynkinType
