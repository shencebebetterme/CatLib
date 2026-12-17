/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 00:44:08 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.VectorPaths

/-! # Trace normalization of the six returning paths
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour.Spin

open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

open MonoidalLinear MonoidalPreadditive BraidedCategory
open Category Preadditive

open Frobenius.Alexander

def unitIso : X empty ≅ 𝟙_ S := by rw [X, labels_empty]; exact fusionUnitClassRepIso ℂ

def start : Retract Y W where
  i := (λ_ Y).inv ≫ unitIso.inv ▷ Y ≫ vacuum.i ▷ Y ≫ (α_ V V Y).hom
  r := (α_ V V Y).inv ≫ vacuum.r ▷ Y ≫ unitIso.hom ▷ Y ≫ (λ_ Y).hom
  retract := by
    simp only [assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Retract.retract_assoc,
      id_whiskerRight, id_comp, Iso.inv_hom_id]

theorem start_proj : start.r ≫ start.i = E := by
  simp only [start, E, proj, assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]

theorem off {a : Label} (ha : a ≠ rho) (f : X a ⟶ W) : f ≫ E = 0 := by
  rw [← start_proj, ← assoc, simple_zero ha (f ≫ start.r), zero_comp]

theorem trace_p (i : I) : (dim vector : ℂ) * tr W (p i ≫ E) = dim (nb i) := by
  obtain ⟨d,hd⟩ := endomorphism_simple_eq_smul_id ℂ (close R (P i))
  symm at hd
  have e : d * dim vector = dim (nb i) := by
    rw [← tr_proj (part i), ← close_trace]
    change _ = tr V (close R (P i))
    rw [hd, map_smul, tr_id, smul_eq_mul]
  have m : tr W (p i ≫ E) = d := by
    rw [p, E, ← assoc, ← assoc, cyclic]
    rw [← assoc, ← close_trace, close_post, close_left, hd, whiskerLeft_smul,
      whiskerLeft_id, Linear.smul_comp, id_comp, map_smul, tr_proj, dim_empty, Complex.ofReal_one,
      smul_eq_mul, mul_one]
  rw [m, mul_comm, e]

theorem start_weight (i : I) :
    (dim vector : ℂ) • (start.i ≫ p i ≫ E) = weight i • start.i := by
  obtain ⟨d,hd⟩ := endomorphism_simple_eq_smul_id ℂ (start.i ≫ p i ≫ start.r)
  symm at hd
  have e := trace_p i
  rw [← start_proj, ← assoc, cyclic, hd, map_smul, smul_eq_mul, tr_id] at e
  have l : (dim vector : ℂ) * d = weight i :=
    mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (dim_pos rho).ne') (by rw [mul_assoc,e,weight_dim])
  rw [← start_proj, ← assoc (p i), ← assoc start.i, hd, Linear.smul_comp, id_comp, smul_smul, l]

def path (i : I) := (weight i)⁻¹ • (start.i ≫ p i)

theorem path_p (i j : I) : path i ≫ p j = if i = j then path i else 0 := by
  rw [path, Linear.smul_comp, assoc, p_mul]
  split <;> simp

theorem path_self (i : I) : path i ≫ p i = path i := by rw [path_p, ite_eq_left rfl]

theorem path_E (i : I) : (dim vector : ℂ) • (path i ≫ E) = start.i := by
  rw [path, Linear.smul_comp, assoc, smul_comm, start_weight, inv_smul_smul₀ (weight_ne i)]

theorem path_ne (i : I) : path i ≠ 0 := by
  intro e
  have h := path_E i
  rw [e, zero_comp, smul_zero] at h
  exact inc_ne start h.symm

theorem path_span (i : I) (f : Y ⟶ W) (h : f ≫ p i = f) :
    ∃ d : ℂ, d • path i = f := by
  have n : path i ≫ V ◁ (part i).r ≠ 0 := by
    intro e
    apply path_ne i
    rw [← path_self i,p,P,proj,whiskerLeft_comp,← assoc,e,zero_comp]
  obtain ⟨d,hd⟩ := span ((adj_symm _ _).mpr (adj_nb i)) n (f ≫ V ◁ (part i).r)
  refine ⟨d,?_⟩
  have e := congrArg (· ≫ V ◁ (part i).i) hd
  simp only [Linear.smul_comp,assoc,← whiskerLeft_comp] at e
  change d • (path i ≫ p i) = f ≫ p i at e
  rw [path_self,h] at e
  exact e


theorem u_rho : u rho = 1 := div_self (twist_ne _)

def entry (i j : I) := cross i j / (q * H i * H j)

theorem path_cross (i j : I) : path i ≫ C.hom ≫ p j = entry i j • path j := by
  have m := block (path_self i) j
  have e := congrArg (· ≫ p j) (path_E i)
  rw [Linear.smul_comp, assoc] at e
  rw [u_rho, one_mul, e,
    show start.i ≫ p j = weight j • path j by rw [path, smul_inv_smul₀ (weight_ne j)]] at m
  have g : path i ≫ p j = (if i = j then (1 : ℂ) else 0) • path j := by
    rw [path_p]; split <;> rename_i e <;> simp [e]
  rw [g, ← add_smul, smul_smul] at m
  apply smul_right_injective _ (bb_ne i j)
  dsimp only
  rw [m, smul_smul, entry, ← mul_div_assoc, cross_eq]
  congr 1
  have nq := q_ne
  have ni := H_ne i
  have nj := H_ne j
  field_simp

theorem path_double (i k j : I) :
    path i ≫ C.hom ≫ p k ≫ C.inv ≫ p j =
      ((H j / H i) * (cross i k * cross k j)) • path j := by
  have m := inverse_block (path_self k) j
  rw [u_rho, one_smul, path_cross] at m
  rw [← assoc (path i), ← assoc (path i ≫ C.hom), assoc (path i) C.hom,
    path_cross, Linear.smul_comp, m, smul_smul, smul_smul]
  congr 1
  unfold b entry
  have nq := q_ne
  have ni := H_ne i
  have nj := H_ne j
  have nk := H_ne k
  field_simp

end CatLib.WZW.SymplecticFour.Spin
