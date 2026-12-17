/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:55:34 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Simple
public import CatLib.Modular.WZW.TypeE8Contraction
public import CatLib.Modular.WZW.ClosedSummand
public import CatLib.Modular.WZW.ClosedSemisimple
public import CatLib.Modular.WZW.ProbeIsolation

/-! # The adjoint summand of the E₈ adjoint square

The matching vector satisfies all the positive divided-power
relations. For k ≥ 3 the tensor product is in the closed alcove,
so this highest vector gives a direct summand, including at k = 3.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "D" k:arg => DynkinType.quantumDatum E₈ k
local notation "M" k:arg => WeightModule.tensor (E8Adjoint.adjoint k) (E8Adjoint.adjoint k)

namespace Matching

theorem killed (k : ℕ) (hk : 1 ≤ k) (i : Fin 8) (n : ℕ) (hn : 0 < n) :
    (M k).obj.ρ (dp (D k) .pos i n) (contraction k) = 0 := by
  rcases (show n = 1 ∨ n = 2 ∨ 2 < n by omega) with rfl | rfl | h
  · exact kill_one k hk i
  · have e := congrArg ((M k).obj.ρ (dp (D k) .pos i 1)) (kill_one k hk i)
    rw [← Module.End.mul_apply,← map_mul,RootFactor.dp_one_mul,map_smul,
      LinearMap.smul_apply,map_zero] at e
    exact (smul_eq_zero.mp e).resolve_left (E8Adjoint.two_ne k i)
  rw [← (M k).proj_dp_of_proj (projected k) .pos i n]
  apply (M k).p.basis.ext_elem
  intro b
  have ne : (M k).p.degree b ≠ degree 0 + displacement (D k) .pos i n := by
    intro e
    have hb := (E8Adjoint.bound_four k b i).2
    rw [e] at hb
    have hn₀ : 0 ≤ degree 0 i := (show ∀ j, 0 ≤ degree 0 j from by decide) i
    simp only [Pi.add_apply,displacement,(D k).diag] at hb
    omega
  rw [WeightBasis.proj_repr,ite_eq_right ne,map_zero,Finsupp.zero_apply]

end Matching

variable {k : ℕ} (hk : 3 ≤ k)
local notation "A" => adjoint (le_trans (by decide) hk)
local notation "H" => le_trans (by decide : 1 ≤ 3) hk

private theorem iso_cancel {l : ℕ} {U V : E₈.WeightModules l}
    (g : U ≅ V) (v : V.obj.V) :
    g.hom.val.hom.hom (g.inv.val.hom.hom v) = v :=
  congrArg (fun f : V ⟶ V => f.val.hom.hom v) g.inv_hom_id

theorem adjoint_occurs {m : ℕ} (f : Fin m → Weight E₈ (k+1))
    (e : (A).integrableModule ⊗ (A).integrableModule ≅ ⨁ fun i => (f i).closedModule (H)) :
    ∃ i, f i = closedLabel (A) := by
  let N := (A).integrableModule ⊗ (A).integrableModule
  let g : N.obj ≅ M k := adjointIso (le_trans (by decide) hk) ⊗ᵢ adjointIso (le_trans (by decide) hk)
  let v := Matching.contraction k
  let w := g.inv.val.hom.hom v
  refine Weight.occurs_of_highest (H) (closedLabel (A)) (X := N) (v := w)
    (Weight.gradedHighest_of_killed (X := N) _ ?_ ?_ ?_) f e
  · have eq := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (WeightModule.comm g.inv (closedLabel (A)).degree)) v
    have hd : (closedLabel (A)).degree = Matching.degree 0 := by
      change (fun i => ((A).val i : ℤ)) = _
      rw [adjoint_val]
      decide +kernel
    exact eq.trans (congrArg g.inv.val.hom.hom (show
      (M k).p.proj (closedLabel (A)).degree v = v by rw [hd]; exact Matching.projected k))
  · intro hz
    have eq : g.hom.val.hom.hom w = v :=
      iso_cancel g v
    exact Matching.nonzero k (eq.symm.trans (by rw [hz,map_zero]))
  intro i n hn
  have eq := g.inv.val.comm (dp (D k) .pos i n) v
  unfold v at eq
  rw [Matching.killed k (H) i n hn,map_zero] at eq
  exact eq.symm

theorem adjoint_retract : Nonempty (Retract (A).integrableModule
    ((A).integrableModule ⊗ (A).integrableModule)) := by
  obtain ⟨m,f,⟨e⟩⟩ := Weight.tensor_decomposition_closed (H) (A) (A)
    (by rw [adjoint_level]; omega)
  obtain ⟨i,hi⟩ := adjoint_occurs hk f e
  let V := fun i => (f i).closedModule (H)
  let d : (A).integrableModule ≅ V i := eqToIso (by unfold V; rw [hi]; rfl)
  let r : Retract (V i) (⨁ V) := ⟨biproduct.ι V i,biproduct.π V i,biproduct.ι_π_self _ _⟩
  exact ⟨(Retract.ofIso d).trans (r.trans (Retract.ofIso e.symm))⟩

end CatLib.WZW.TypeE8
