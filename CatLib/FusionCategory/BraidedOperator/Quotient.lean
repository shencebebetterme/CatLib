/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 00:24:33 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Fitting
public import CatLib.FusionCategory.BraidedOperator.Evaluation
public import CatLib.FusionCategory.BraidedOperator.Clifford

/-! # A spectral obstruction to triviality of the coefficient algebra -/

@[expose] public section
noncomputable section
namespace CatLib.BraidedOperator
open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {A W N L : C} [MonObj A]

/-- Invertibility in a faithful representation implies right invertibility
in the finite-dimensional algebra of operators. -/
theorem right_inverse (j : A ⟶ (matrixAlgebra N).X) [IsMonHom j] [Mono j]
    (g : W ⟶ W ⊗ A) [Mono (evaluate ((taut N).restrict j) g)] :
    ∃ b : W ⟶ W ⊗ A, compose b g = constant A (𝟙 W) := by
  let F : (W ⟶ W ⊗ A) →ₗ[ℂ] (W ⟶ W ⊗ A) := {
    toFun f := compose f g
    map_add' := by intros; simp [compose, Preadditive.add_comp]
    map_smul' := by intros; simp [compose, Linear.smul_comp] }
  apply (LinearMap.surjective_of_injective (f := F) ?_) (constant A (𝟙 W))
  intro a b e
  apply eval_injective j
  apply (cancel_mono (evaluate ((taut N).restrict j) g)).mp
  rw [← eval_compose, ← eval_compose]
  exact congrArg (evaluate ((taut N).restrict j)) e

theorem no_scalar (j : A ⟶ (matrixAlgebra N).X) [IsMonHom j] [Mono j]
    (p : W ⟶ W ⊗ A) (c : W ≅ W) (l : L ⟶ W) (z : ℂ)
    (eig : l ≫ c.hom = z • l)
    (rel : let x := evaluate ((taut N).restrict j) p
           x ≫ c.inv ▷ N ≫ x = -(c.hom ▷ N))
    (inv : let x := evaluate ((taut N).restrict j) p
           Mono (x ≫ x + z ^ 2 • 𝟙 (W ⊗ N)))
    {Q : C} [MonObj Q] (q : A ⟶ Q) [IsMonHom q] (nz : l ▷ Q ≠ 0) :
    ¬ ∀ f : L ⟶ W ⊗ Q, ∃ b : ℂ, f = b • constant Q l := by
  intro h
  let a := (taut N).restrict j
  let d := (regular Q).restrict q
  let t := evaluate d p
  have rel' : t ≫ c.inv ▷ Q ≫ t = -(c.hom ▷ Q) := by
    have e : compose p (compose (constant A c.inv) p) = -constant A c.hom := by
      apply eval_injective j
      rw [eval_compose, eval_compose, eval_constant, map_neg, eval_constant]
      exact rel
    rw [← eval_constant d c.inv, ← eval_constant d c.hom]
    unfold t
    rw [← eval_compose, ← eval_compose, e, map_neg]
  let g := compose p p + z ^ 2 • constant A (𝟙 W)
  have mono : Mono (evaluate a g) := by
    rw [show g = _ from rfl, map_add, map_smul, eval_compose, eval_constant, id_whiskerRight]
    exact inv
  obtain ⟨b, hb⟩ := right_inverse j g
  have ep : Epi (t ≫ t + z ^ 2 • 𝟙 (W ⊗ Q)) := by
    have e := congrArg (evaluate d) hb
    simp only [g, eval_compose, eval_constant, id_whiskerRight, map_add, map_smul] at e
    exact epi_of_epi_fac e
  obtain ⟨r, hr⟩ := h (l ≫ p ≫ W ◁ q)
  have scale (f : L ⟶ W ⊗ A) (y : ℂ) (e : f ≫ W ◁ q = y • constant Q l) :
      evaluate d f = y • (l ▷ Q) := by
    have ee : f ≫ W ◁ q = constant Q (y • l) := by
      rw [e, constant, constant, Linear.smul_comp]
    rw [show d = _ from rfl, eval_reduce q f _ ee, MonoidalLinear.smul_whiskerRight]
  have tr : l ▷ Q ≫ t = r • (l ▷ Q) := by
    have w := scale (l ≫ p) r (by rw [Category.assoc,hr])
    rw [evaluate_eq, ins, comp_whiskerRight, Category.assoc, Category.assoc] at w
    unfold t
    rw [evaluate_eq, ins, Category.assoc (p ▷ Q)]
    exact w
  have eq : l ▷ Q ≫ c.hom ▷ Q = z • (l ▷ Q) := by
    rw [← comp_whiskerRight, eig, MonoidalLinear.smul_whiskerRight]
  have qi : z • (l ▷ Q ≫ c.inv ▷ Q) = l ▷ Q := by
    rw [← Linear.smul_comp, ← eq, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
      id_whiskerRight, Category.comp_id]
  have zero : l ▷ Q ≫ (t ≫ t + z ^ 2 • 𝟙 (W ⊗ Q)) = 0 := by
    have w := congrArg (fun x => z • (l ▷ Q ≫ x)) rel'
    rw [← Category.assoc, tr, Linear.smul_comp, smul_comm z r, ← Category.assoc,
      ← Linear.smul_comp, qi, tr, Preadditive.comp_neg, eq, smul_neg, smul_smul z] at w
    rw [Preadditive.comp_add, ← Category.assoc, tr, Linear.smul_comp, tr, Linear.comp_smul,
      Category.comp_id, w, pow_two, neg_add_cancel]
  have iso := (LocallyFinite.finite_length (k := ℂ) (W ⊗ Q)).isIso_of_epi
    (t ≫ t + z ^ 2 • 𝟙 (W ⊗ Q))
  exact nz ((cancel_mono (t ≫ t + z ^ 2 • 𝟙 (W ⊗ Q))).mp (by rw [zero, zero_comp]))

variable [BraidedCategory C]

theorem constant_ne {Q : C} [MonObj Q] (hq : IsConnectedEtaleAlgebraObject ℂ Q)
    (l : L ⟶ W) (hl : l ≠ 0) : constant Q l ≠ 0 := by
  have ne : η[Q] ≠ 0 := by
    intro e
    obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < Module.finrank ℂ (𝟙_ C ⟶ Q) by rw [hq.2]; exact one_pos)
    have hz : 𝟙 Q = 0 := by rw [← (λ_ Q).inv_hom_id, ← MonObj.one_mul Q, e]; simp
    exact hx (by rw [← Category.comp_id x, hz, comp_zero])
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let := mono_of_nonzero_from_simple ne
  let := (tensorLeftAdjunction W Wᘁ).isRightAdjoint
  let : Mono (W ◁ η[Q]) := (tensorLeft W).map_mono _
  exact fun h => hl ((cancel_mono ((ρ_ W).inv ≫ W ◁ η[Q])).mp (by rw [zero_comp]; exact h))

/-- A commuting operator conjugating the inverse crossing to the negative
crossing forces a larger channel in a connected étale algebra when the
negative of the squared eigenvalue is absent from its spectrum. -/
theorem exists_larger_channel (N : C) (n : 𝟙 N ≠ 0)
    (x : W ⊗ N ⟶ W ⊗ N) (comm : Comm (entry x) (entry x))
    (c : W ≅ W) (l : L ⟶ W) (hl : l ≠ 0) (z : ℂ) (eig : l ≫ c.hom = z • l)
    (rel : x ≫ c.inv ▷ N ≫ x = -(c.hom ▷ N))
    (inv : Mono (x ≫ x + z ^ 2 • 𝟙 (W ⊗ N))) :
    ∃ (Q : C) (_ : MonObj Q), IsConnectedEtaleAlgebraObject ℂ Q ∧
      1 < Module.finrank ℂ (L ⟶ W ⊗ Q) := by
  obtain ⟨B,m,j,mj,cj,hj,f,hf⟩ := subalgebra (entry x) comm
  let a := (taut N).restrict j
  have nz : 𝟙 B ≠ 0 := by
    intro e
    have w : η[B] = 0 := by rw [← Category.comp_id η[B], e, comp_zero]
    apply n
    rw [← (λ_ N).inv_hom_id, ← a.one, w]
    simp
  obtain ⟨Q,q,_,mq,hq⟩ := Frobenius.exists_etale_quotient ℂ B nz
  refine ⟨Q.X, _, hq, ?_⟩
  have nc := constant_ne (Q := Q.X) hq l hl
  have nl : l ▷ Q.X ≠ 0 := by
    intro e
    apply nc
    rw [constant, ← Category.assoc, rightUnitor_inv_naturality, Category.assoc,
      ← whisker_exchange, e]
    simp
  by_contra! small
  have one := le_antisymm small (show 0 < Module.finrank ℂ (L ⟶ W ⊗ Q.X) from
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,nc⟩)
  let p := tensorLeftHomEquiv W W (Wᘁ) B f
  have eq : evaluate a p = x := eval_entry_of_factor j x f hf
  apply no_scalar j p c l z eig (by change evaluate a p ≫ _ ≫ evaluate a p = _; rw [eq]; exact rel)
    (by change Mono (evaluate a p ≫ evaluate a p + _); rw [eq]; exact inv) q nl
  intro t
  obtain ⟨b,h⟩ := (finrank_eq_one_iff_of_nonzero' _ nc).mp one t
  exact ⟨b,h.symm⟩

variable {V : C}

private theorem anticomm_pair (s : V ⊗ N ⟶ V ⊗ N) (h : Rel s s (-1)) :
    onPair s V ≫ (β_ V V).hom ▷ N ≫ onPair s V ≫ (β_ V V).inv ▷ N =
      -((β_ V V).hom ▷ N ≫ onPair s V ≫ (β_ V V).inv ▷ N ≫ onPair s V) := by
  apply (cancel_epi (α_ V V N).inv).mp
  apply (cancel_mono (α_ V V N).hom).mp
  simp only [Rel, first, cross, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom,
    whiskerRightIso_hom, whiskerRightIso_inv, neg_one_smul, Category.assoc] at h
  simpa only [onPair, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    Preadditive.neg_comp, Preadditive.comp_neg] using h

/-- An involution whose two braided placements anticommute supplies a
connected étale algebra enlarging any crossing channel without a partner
of opposite squared eigenvalue. -/
theorem etale_of_clifford (N : C) (n : 𝟙 N ≠ 0) (s : V ⊗ N ⟶ V ⊗ N)
    (square : s ≫ s = 𝟙 _) (anti : Rel s s (-1))
    (l : L ⟶ V ⊗ V) (hl : l ≠ 0) (z : ℂ) (eig : l ≫ (β_ V V).hom = z • l)
    (gap : IsIso ((β_ V V).hom ≫ (β_ V V).hom + z ^ 2 • 𝟙 (V ⊗ V))) :
    ∃ (Q : C) (_ : MonObj Q), IsConnectedEtaleAlgebraObject ℂ Q ∧
      1 < Module.finrank ℂ (L ⟶ (V ⊗ V) ⊗ Q) := by
  let u := onPair s V
  let c := (β_ V V).hom
  have sq : u ≫ u = 𝟙 _ := by
    unfold u onPair
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      square, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]
  have sq' {P : C} (f : (V ⊗ V) ⊗ N ⟶ P) : u ≫ u ≫ f = f := by
    rw [← Category.assoc,sq,Category.id_comp]
  have ui : IsIso u := ⟨u,sq,sq⟩
  apply exists_larger_channel N n _ (comm_sandwich anti c) (β_ V V) l hl z eig
  · change (u ≫ c ▷ N ≫ u) ≫ (β_ V V).inv ▷ N ≫ u ≫ c ▷ N ≫ u = -(c ▷ N)
    have h : u ≫ c ▷ N ≫ u ≫ (β_ V V).inv ▷ N = - (c ▷ N ≫ u ≫ (β_ V V).inv ▷ N ≫ u) :=
      anticomm_pair s anti
    simp only [Category.assoc]
    slice_lhs 1 4 => rw [h]
    simp only [Category.assoc, Preadditive.neg_comp, c, ← comp_whiskerRight_assoc,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp, sq, Category.comp_id]
  · change Mono ((u ≫ c ▷ N ≫ u) ≫ (u ≫ c ▷ N ≫ u) + z ^ 2 • 𝟙 _)
    have e : (u ≫ c ▷ N ≫ u) ≫ (u ≫ c ▷ N ≫ u) + z ^ 2 • 𝟙 _ =
        u ≫ (c ≫ c + z ^ 2 • 𝟙 _) ▷ N ≫ u := by
      simp only [MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
        comp_whiskerRight, id_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
        Linear.smul_comp, Linear.comp_smul, Category.assoc, sq', Category.id_comp, sq]
    rw [e]
    unfold c
    infer_instance

end CatLib.BraidedOperator
