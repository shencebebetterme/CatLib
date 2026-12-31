/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:09:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PivotReduction
public import CatLib.FusionCategory.Frobenius.DiagonalRelations

/-! # Principal charts and valuation tests for collision arrangements -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open Mixed IsLocalRing
variable {N G : Type} [Field N] [Algebra ℂ N] [Group G]
    {V : ValuationSubring ℂ} {W : ValuationSubring N} {z y : Fin n → N}
    {ρ : G →* RingAut N} {m : ℕ} {a : Form n → Nˣ}
    {i : Choice (Form n)} {h : AlgebraicIndependent k x} {hn : (n:k) ≠ 0}

def piece (V : ValuationSubring ℂ) (a : Form n → Nˣ) (i : Choice (Form n))
    (y : Fin n → N) : Subring N :=
  baseRing (scalar V N) (weight a) i ⊔ poly (scalar V N) y

variable (f : Flag k (values (units h hn)) i n) (val : ∀ b, (a b).val = form z b)
    (root : y ^ m = ratios f.pivot z)

include val in
omit [Algebra ℂ N] in
theorem ratio_coord :
    values (f.coord a) = ratios f.pivot z := by
  funext j
  rw [ratios,values,Flag.coord,Units.val_div_eq_div_val,val,val]

include val root in
theorem piece_params (V : ValuationSubring ℂ) (ind : AlgebraicIndependent ℂ y) :
    ∃ b, Parameters (scalar V N) y (piece V a i y) b := by
  apply Parameters.exists_of_principal (atVars_inj _ ind)
  obtain ⟨d,p⟩ := principal_chart f (compatible z h hn (scalar V N) a val)
  refine ⟨d,p.of_larger ?_ le_sup_right le_sup_left (fun _ u v => sup_le v u)⟩
  rw [ratio_coord f val,← root]
  exact poly_le (poly_scalar _ _) fun j => Subring.pow_mem _ (poly_coord _ _ j) m

include val root in
theorem piece_gauss (g : Gauss V W z) (nz : (n : ResidueField V) ≠ 0) (p : 0 < m) :
    Gauss V W y ∧ piece V a i y ≤ W.toSubring := by
  have t : Gauss V W y := Gauss.roots (by rw [root]; exact (spanning h hn f).gauss g nz) p
  refine ⟨t,sup_le ?_ (poly_le g.spec t.vars)⟩
  apply generates _ _ g.spec
  intro s j _
  change _ ∈ W
  rw [← W.valuation_le_one_iff,Units.val_div_eq_div_val,map_div₀,val,val,
    form_unit g nz,form_unit g nz,div_one]

include root in
omit [Algebra ℂ N] in
theorem pivot_size (axis : ∀ j, W.valuation (y j) = 1)
    (ne : ∀ d, form z d ≠ 0) (j) : W.valuation (form z (f.pivot j)) = 1 := by
  have step (i : Fin n) : W.valuation (form z (f.pivot i.castSucc)) =
      W.valuation (form z (f.pivot i.succ)) := by
    have eq : W.valuation (y i ^ m) = W.valuation (ratios f.pivot z i) :=
      congrArg W.valuation (congrFun root i)
    rw [map_pow,axis,one_pow,ratios,map_div₀] at eq
    exact (div_eq_one_iff_eq (W.valuation.ne_zero_iff.mpr (ne _))).mp eq.symm
  have first (i) : W.valuation (form z (f.pivot 0)) = W.valuation (form z (f.pivot i)) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih => exact ih.trans (step j)
  obtain ⟨u,hu⟩ := (spanning h hn f).one
  rw [← first,first u,hu,form,map_one]

include val root in
theorem piece_open (le : piece V a i y ≤ W.toSubring)
    (axis : ∀ j, W.valuation (y j) = 1) (b : Form n) : W.valuation (form z b) = 1 := by
  have v := pivot_size f root axis (fun b => (val b) ▸ (a b).ne_zero) (f.tier b)
  have inc : baseRing (scalar V N) (weight a) i ≤ W.toSubring := le_sup_left.trans le
  have co : ∀ j, (f.coord a j).val ∈ W.toSubring :=
    fun j => inc (f.coords (chart _ _ i) j)
  have mem := f.units (compatible z h hn (scalar V N) a val)
    (fun c => inc (base_scalar _ _ _ c)) co b
  have inv := inc (f.unit_inv (chart _ _ i) b)
  have t : W.valuation (f.unit a b).val = 1 :=
    (W.valuation_eq_one_iff (⟨_,mem⟩ : W)).mp
      (IsUnit.of_mul_eq_one ⟨_,inv⟩ (Subtype.ext (f.unit a b).val_inv))
  rwa [Flag.unit,Units.val_div_eq_div_val,val,val,map_div₀,v,div_one] at t

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
