/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/ErasingStrand and
Lemmas/ConfigurationSpace/StrandSplitting.
-/
module

public import CatLib.BraidGroup.Configuration.Fibration
public import CatLib.BraidGroup.Configuration.CombingComparison
public import CatLib.BraidGroup.Pure.Factors

/-! # Geometric combing of pure braids

Erasing the last strand and moving it in the punctured plane split the ordered
configuration group as a tower of semidirect products. The factors are defined
by actual motions of the points.
-/

@[expose] public section

open Function MulOpposite CatLib.ArtinBraid
open scoped SemidirectProduct

namespace CatLib.PlaneConfiguration

noncomputable section

/-- The subgroup obtained by moving just one point and adjoining the later strands. -/
def strandSubgroup : ∀ n : ℕ, Fin n → Subgroup (PureLoops n)
  | 0, k => k.elim0
  | n + 1, k => Fin.lastCases (fibreHom n).range
      (fun i => (strandSubgroup n i).map (adjoinStrand n)) k

/-- There is one pure braid on no strands. -/
instance subsingleton_zero : Subsingleton (PureLoops 0) := by
  have h : ∀ p : FundamentalGroup (Ordered 0) (origin 0).val,
      p = 1 := by
    intro p
    induction p using loop_induction with
    | mk γ =>
      apply CategoryTheory.End.ext
      exact (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
        Subtype.ext (funext fun k => k.elim0)))).trans (Path.Homotopic.Quotient.mk_refl _)
  exact ⟨fun a b => unop_injective ((h _).trans (h _).symm)⟩

/-- The algebraic model of the ordered fundamental group, including the empty tuple. -/
def orderedPure : ∀ n, PureLoops n ≃* (endpointPerm n).ker
  | 0 => by
    have := ArtinBraid.subsingleton_of_le_one (n := 0) (by omega)
    let _ : Unique (PureLoops 0) := uniqueOfSubsingleton 1
    let _ : Unique ↥((endpointPerm 0).ker) := uniqueOfSubsingleton 1
    exact MulEquiv.ofUnique
  | n+1 => pureEquiv n

theorem subsingleton_one : Subsingleton (PureLoops 1) := by
  have := ArtinBraid.subsingleton_of_le_one (n := 1) le_rfl
  exact (orderedPure 1).injective.subsingleton

theorem orderedPure_adjoin {m : ℕ} (a : PureLoops m) :
    orderedPure (m+1) (adjoinStrand _ a) = Pure.inclSucc _ (orderedPure m a) := by
  cases m with
  | zero =>
    have := ArtinBraid.subsingleton_of_le_one (n := 1) le_rfl
    exact Subsingleton.elim _ _
  | succ m => exact pureEquiv_adjoin a

theorem orderedPure_erase {m : ℕ} (a : PureLoops (m+1)) :
    (combing m a).right = orderedPure m (eraseStrand m a) := by
  cases m with
  | zero =>
    have := ArtinBraid.subsingleton_of_le_one (n := 0) (by omega)
    exact Subsingleton.elim _ _
  | succ m => exact combing_right a

/-- The conjugation action in geometric combing is the ordinary Artin action. -/
def strandAction (m : ℕ) : PureLoops m →* MulAut (FreeGroup (Fin m)) :=
  (pureArtin m).comp (orderedPure m).toMonoidHom

/-- The split product of motions, obtained by transporting Artin's combing. -/
def joinStrands (m : ℕ) :
    FreeGroup (Fin m) ⋊[strandAction m] PureLoops m ≃* PureLoops (m+1) :=
  (SemidirectProduct.congr (MulEquiv.refl _) (orderedPure m)
    (φ₁ := strandAction m) (φ₂ := pureArtin m) (fun _ => rfl)).trans (combing m).symm

theorem joinStrands_adjoin {m : ℕ} (a : PureLoops m) :
    joinStrands m (SemidirectProduct.inr a) = adjoinStrand _ a := by
  cases m with
  | zero => exact @Subsingleton.elim _ subsingleton_one _ _
  | succ m => exact combing_symm_inr_adjoin a

theorem erase_joinStrands {m : ℕ} (a : FreeGroup (Fin m) ⋊[strandAction m] PureLoops m) :
    eraseStrand m (joinStrands m a) = a.right := by
  apply (orderedPure m).injective
  rw [← orderedPure_erase]
  change (combing m ((combing m).symm _)).right = _
  rw [MulEquiv.apply_symm_apply]
  rfl

def lastMotion (m : ℕ) : FreeGroup (Fin m) →* PureLoops (m+1) :=
  (joinStrands m).toMonoidHom.comp SemidirectProduct.inl

theorem lastMotion_range (m : ℕ) : (lastMotion m).range = (eraseStrand m).ker := by
  ext a
  constructor
  · rintro ⟨x,rfl⟩
    exact erase_joinStrands (SemidirectProduct.inl x)
  · obtain ⟨⟨x,y⟩,rfl⟩ := (joinStrands m).surjective a
    rw [MonoidHom.mem_ker,erase_joinStrands]
    intro h
    exact ⟨x,by change y = 1 at h; subst y;rfl⟩

/-- One step of combing: `P_{m+1}` is the semidirect product of a free group by `P_m`, which acts
by conjugation through adjoining a strand. -/
theorem exists_semidirect (m : ℕ) :
    ∃ (φ : PureLoops m →* MulAut (FreeGroup (Fin m)))
      (ψ : FreeGroup (Fin m) →* PureLoops (m + 1)),
      Injective ψ ∧ ψ.range = (eraseStrand m).ker ∧
        (∀ y x, ψ (φ y x) = adjoinStrand m y * ψ x * (adjoinStrand m y)⁻¹) ∧
          ∃ e : FreeGroup (Fin m) ⋊[φ] PureLoops m ≃* PureLoops (m + 1),
            ∀ x y, e ⟨x, y⟩ = ψ x * adjoinStrand m y := by
  refine ⟨strandAction m,lastMotion m,(joinStrands m).injective.comp
    SemidirectProduct.inl_injective,lastMotion_range m,?_,joinStrands m,?_⟩
  · intro y x
    change joinStrands m (SemidirectProduct.inl _) =
      _ * joinStrands m (SemidirectProduct.inl x) * _
    simp only [SemidirectProduct.inl_aut,map_mul,map_inv,joinStrands_adjoin]
  · intro x y
    rw [SemidirectProduct.mk_eq_inl_mul_inr,map_mul,joinStrands_adjoin]; rfl

theorem mem_strandSubgroup_iff {n : ℕ} (k : Fin n) (a : PureLoops n) :
    a ∈ strandSubgroup n k ↔ orderedPure n a ∈ (Pure.strandHom n k).range := by
  induction n with
  | zero => exact k.elim0
  | succ m ih =>
    induction k using Fin.lastCases with
    | last =>
      rw [strandSubgroup,Fin.lastCases_last,← ker_eraseStrand,← lastMotion_range]
      have he (x : FreeGroup (Fin m)) : orderedPure (m+1) (lastMotion m x) =
          Pure.strandHom (m+1) (Fin.last m) x := by
        have e : lastMotion m x = (combing m).symm (SemidirectProduct.inl x) := by
          unfold lastMotion joinStrands
          simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.trans_apply]
          congr 1
          apply SemidirectProduct.ext
          · rfl
          · exact map_one (orderedPure m)
        rw [e]
        change pureEquiv m ((pureEquiv m).symm ((ArtinBraid.combing m).symm
          (SemidirectProduct.inl x))) = _
        rw [MulEquiv.apply_symm_apply]
        exact Subtype.ext ((combing_symm_inl m x).trans (Pure.strandHom_last x).symm)
      exact ⟨fun ⟨x,h⟩ => ⟨x, (he x).symm.trans (congrArg _ h)⟩,
        fun ⟨x,h⟩ => ⟨x,(orderedPure _).injective ((he x).trans h)⟩⟩
    | cast k =>
      rw [strandSubgroup,Fin.lastCases_castSucc]
      constructor
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨x,hx⟩ := (ih k a).mp ha
        exact ⟨x,by rw [Pure.strandHom_castSucc,hx,orderedPure_adjoin]⟩
      · rintro ⟨x,hx⟩
        let b := (orderedPure m).symm (Pure.strandHom m k x)
        refine ⟨b,(ih k b).mpr ⟨x,((orderedPure m).apply_symm_apply _).symm⟩,?_⟩
        apply (orderedPure (m+1)).injective
        rw [orderedPure_adjoin,← hx,Pure.strandHom_castSucc]
        simp [b]

/-- Iterated semidirect products with successive free ranks from one to the
predecessor of the number of stages. -/
def IsIteratedFreeSemidirect : ℕ → ∀ (G : Type) [Group G], Prop
  | 0, G, _ => Subsingleton G
  | 1, G, _ => Subsingleton G
  | n + 2, G, _ => ∃ (H : Type) (_ : Group H) (φ : H →* MulAut (FreeGroup (Fin (n + 1)))),
      IsIteratedFreeSemidirect (n + 1) H ∧
        Nonempty (G ≃* FreeGroup (Fin (n + 1)) ⋊[φ] H)

/-- The pure braid groups are iterated semidirect products of free groups. -/
theorem isIteratedFreeSemidirect :
    ∀ n, IsIteratedFreeSemidirect n (PureLoops n)
  | 0 => subsingleton_zero
  | 1 => subsingleton_one
  | n + 2 => by
    obtain ⟨φ, ψ, -, -, -, e, -⟩ := exists_semidirect (n + 1)
    exact ⟨_, inferInstance, φ, isIteratedFreeSemidirect (n + 1), ⟨e.symm⟩⟩

/-- Every pure braid is in one way a product of braids of single strands, the last strand
first. -/
theorem existsUnique_strand_factors (n : ℕ) (x : PureLoops n) :
    ∃! b : Fin n → PureLoops n,
      (∀ k, b k ∈ strandSubgroup n k) ∧ ((List.ofFn b).reverse).prod = x := by
  let e := orderedPure n
  let c := fun k : Fin n => Pure.strandHom n k (combedForm n (e x) k)
  have h (b : Fin n → PureLoops n) :
      e (List.ofFn b).reverse.prod = ((List.finRange n).reverse.map fun k => e (b k)).prod := by
    rw [map_list_prod,List.ofFn_eq_map,← List.map_reverse,List.map_map]
    rfl
  refine ⟨fun k => e.symm (c k),⟨fun k => (mem_strandSubgroup_iff k _).mpr ?_,?_⟩,?_⟩
  · exact ⟨_,(e.apply_symm_apply _).symm⟩
  · apply e.injective
    rw [h]
    simp only [MulEquiv.apply_symm_apply]
    exact Pure.prod_strandHom_combedForm _
  · rintro b ⟨hb,hb'⟩
    funext k
    apply e.injective
    rw [MulEquiv.apply_symm_apply]
    exact Pure.eq_strandHom_combedForm (fun j => (mem_strandSubgroup_iff j _).mp (hb j))
      ((h b).symm.trans (congrArg e hb')) k

end
end CatLib.PlaneConfiguration
