/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.CharacterBasis
public import CatLib.HopfAlgebra.Quantum.Bialgebra
public import CatLib.HopfAlgebra.Representation.Laws

/-! # Tensor products of ordinary type-one modules

Use the ordinary coproduct on the Drinfeld–Jimbo algebra. In the root-lattice
presentation the weights are additive maps. A basis in the original presentation
records their coordinates as integral weights on the nodes.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup

open ModuleRep Hopf TensorProduct
variable {I k V W : Type*} [Field k] (D : Datum k I)
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : U D →ₐ[k] Module.End k V) (σ : U D →ₐ[k] Module.End k W)

/-- The action in the root-lattice presentation. -/
abbrev rootAction := ρ.comp (rootLatticeEquiv D).symm.toAlgHom

/-- The ordinary character of a representation in the root-lattice presentation. -/
abbrev rootCharacter := character D.rootLattice (Action (rootAction D ρ))

/-- The original generators detect the weight of a vector for the root lattice. -/
theorem mem_rootWeightSpace_iff (v : V) (x : I → ℤ) :
    Action.of (rootAction D ρ) v ∈ weightSpace D.rootLattice
        (Action (rootAction D ρ)) (D.weight x) ↔
      ∀ i, ρ (K D i) v = weight (D.param i) (x i) • v := by
  rw [mem_weightSpace_rootLattice_iff]
  apply forall_congr'
  intro i
  change D.rootLattice.toral (D.rootLattice.root i) • _ =
    ((D.q ^ D.weight x (D.rootLattice.root i) : kˣ) : k) • _ ↔ _
  rw [← LatticeDatum.ofRoot_K, ← rootLatticeEquiv_apply,
    LatticeDatum.weight_rootLattice_root, Action.smul_of, ← map_smul,
    (Action.of _).injective.eq_iff]
  simp only [rootAction, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply, weight, Datum.param, zpow_mul, zpow_natCast]

/-- In finite dimension the type-one condition is equivalent to the existence
of a basis of simultaneous torus eigenvectors with integral weights. -/
theorem typeOne_iff_basis [FiniteDimensional k V] :
    D.IsTypeOneModule (Action ρ) ↔ ∃ (n : ℕ) (b : Module.Basis (Fin n) k V)
      (x : Fin n → I → ℤ), ∀ j i, ρ (K D i) (b j) = weight (D.param i) (x j i) • b j := by
  classical
  let e := Action.of ρ
  let S : Set V := {v | ∃ x : I → ℤ, ∀ i, ρ (K D i) v = weight (D.param i) (x i) • v}
  have he : D.IsTypeOneModule (Action ρ) ↔ Submodule.span k S = ⊤ := by
    have h : {v : Action ρ | ∃ m : I → ℤ, ∀ i,
        K D i • v = weight (D.param i) (m i) • v} = e '' S := by
      ext v
      obtain ⟨v, rfl⟩ := e.surjective v
      simp only [S, e, Set.mem_image, exists_eq_right, Set.mem_ofPred_eq, Action.smul_of,
        ← map_smul, (Action.of _).injective.eq_iff]
    rw [Datum.IsTypeOneModule, h, ← LinearEquiv.coe_toLinearMap, Submodule.span_image,
      ← LinearEquiv.range e, ← Submodule.map_top,
      (Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective).eq_iff]
  rw [he]
  constructor
  · intro h
    obtain ⟨f, hf, hspan, hlin⟩ := Submodule.exists_fun_fin_finrank_span_eq k S
    choose x hx using hf
    refine ⟨_, Module.Basis.mk hlin (hspan.trans h).ge, x, ?_⟩
    simpa only [Module.Basis.mk_apply] using hx
  · rintro ⟨n, b, x, hx⟩
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span (show b j ∈ S from ⟨x j, hx j⟩)

variable {D ρ σ}

theorem rootCharacter_eq_sum {ι : Type*} [Fintype ι] (hq : ¬ IsOfFinOrder D.q)
    (b : Module.Basis ι k V) (x : ι → I → ℤ)
    (hb : ∀ j i, ρ (K D i) (b j) = weight (D.param i) (x j i) • b j) :
    rootCharacter D ρ = ∑ j, AddMonoidAlgebra.single (D.weight (x j)) (1 : ℤ) := by
  refine character_eq_sum_of_basis (D.generic_powers hq) (b.map (Action.of (rootAction D ρ)))
    (fun j => D.weight (x j)) fun j => ?_
  rw [Module.Basis.map_apply, mem_rootWeightSpace_iff]
  exact hb j

/-- The diagonal action on the tensor basis adds the two weights. -/
theorem tensor_basis_weight {ι η : Type*} (b : Module.Basis ι k V) (c : Module.Basis η k W)
    {x : ι → I → ℤ} {y : η → I → ℤ}
    (hb : ∀ j i, ρ (K D i) (b j) = weight (D.param i) (x j i) • b j)
    (hc : ∀ j i, σ (K D i) (c j) = weight (D.param i) (y j i) • c j)
    (a : ι × η) (i : I) :
    tensorRep ρ σ (K D i) ((b.tensorProduct c) a) =
      weight (D.param i) ((x a.1 + y a.2) i) • (b.tensorProduct c) a := by
  rw [tensorRep_of_isGroupLikeElem _ _ (isGroupLike_K D i), Module.Basis.tensorProduct_apply,
    TensorProduct.map_tmul, hb, hc, smul_tmul_smul, Pi.add_apply, weight, weight, weight,
    zpow_add, Units.val_mul]

variable [FiniteDimensional k V] [FiniteDimensional k W]

theorem isTypeOne_tensorRep (hV : D.IsTypeOneModule (Action ρ)) (hW : D.IsTypeOneModule (Action σ)) :
    D.IsTypeOneModule (Action (tensorRep ρ σ)) := by
  obtain ⟨n, b, x, hb⟩ := (typeOne_iff_basis D ρ).mp hV
  obtain ⟨m, c, y, hc⟩ := (typeOne_iff_basis D σ).mp hW
  let e := finProdFinEquiv (m := n) (n := m)
  refine (typeOne_iff_basis D _).mpr ⟨_, (b.tensorProduct c).reindex e,
    fun i => x (e.symm i).1 + y (e.symm i).2, fun j i => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact tensor_basis_weight b c hb hc _ _

/-- The formal character of a tensor product is the product of the formal characters. -/
theorem rootCharacter_tensorRep (hq : ¬ IsOfFinOrder D.q)
    (hV : D.IsTypeOneModule (Action ρ)) (hW : D.IsTypeOneModule (Action σ)) :
    rootCharacter D (tensorRep ρ σ) = rootCharacter D ρ * rootCharacter D σ := by
  obtain ⟨n, b, x, hb⟩ := (typeOne_iff_basis D ρ).mp hV
  obtain ⟨m, c, y, hc⟩ := (typeOne_iff_basis D σ).mp hW
  rw [rootCharacter_eq_sum hq (b.tensorProduct c) (fun a => x a.1 + y a.2)
        (tensor_basis_weight b c hb hc),
      rootCharacter_eq_sum hq b x hb, rootCharacter_eq_sum hq c y hc,
      Finset.sum_mul_sum, Fintype.sum_prod_type]
  simp only [CartanDatum.weight_add, AddMonoidAlgebra.single_mul_single, mul_one]

end CatLib.QuantumGroup
