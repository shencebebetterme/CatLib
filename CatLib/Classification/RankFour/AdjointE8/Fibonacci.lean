/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:58:04 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.CenterRows
public import CatLib.FusionCategory.Grothendieck.ObjectClasses
public import CatLib.FusionCategory.Fibonacci.TrivalentPhase
public import CatLib.FusionCategory.FibonacciAction
public import CatLib.FusionCategory.Center.RelativeInductionWeight

/-! # The central Fibonacci subcategory of every adjoint E₈ realization

The central lift of the unique simple of golden dimension generates a
Fibonacci fusion subcategory. Its monodromy on the trivalent channel is
a primitive fifth root, independently of a pivotal or unitary structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory FusionCenter Limits
open scoped Classical goldenRatio
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

local notation "T" => Model.adjointE8.table

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)

include h

/-- Only label one has golden dimension. -/
theorem golden_iff (i : Fin 4) : fusionFPDim ℂ (e i).rep = φ ↔ i = 1 := by
  let := Fintype.ofEquiv _ e
  let d (i : Fin 4) := fusionFPDim ℂ (e i).rep
  have u : d 0 = 1 := by
    unfold d
    rw [(Model.adjointE8.table_laws.simple_labels ℂ e h).1]
    exact (fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ)).trans (fusionFPDim_unit ℂ)
  have prod (i : Fin 4) : d i ^ 2 = ∑ j, (T i i j : ℝ) * d j := by
    rw [← h, sq]
    unfold d
    rw [← fusionFPDim_tensor, fusionFPDim_sum_simples, ← e.sum_comp]
    rfl
  have low (i : Fin 4) : 1 ≤ d i :=
    one_le_fusionFPDim_of_nonzero ℂ (e i).rep (Simple.not_isZero _)
  change d i = φ ↔ _
  constructor
  · intro eq
    by_contra ne
    have a := prod i
    rw [eq,Real.goldenRatio_sq,Fin.sum_univ_four] at a
    fin_cases i <;> try contradiction
    all_goals
      norm_num [Model.table,selfDualTable,Matrix.cons_val] at a
      linarith only [a,u,low 1,low 2,low 3,Real.one_lt_goldenRatio,Real.goldenRatio_lt_two]
  · rintro rfl
    apply fibonacci_fpDim ℂ
    change d 1 ^ 2 = 1 + d 1
    rw [prod, Fin.sum_univ_four,u]
    norm_num [Model.table,selfDualTable,Matrix.cons_val]

/-- The central lift closes under the Fibonacci tensor square. -/
theorem central_fibonacci :
    ∃ j : SimpleClass (Center C), Nonempty (j.rep.1 ≅ (e 1).rep) ∧
      Nonempty (j.rep ⊗ j.rep ≅ (𝟙_ (Center C)) ⊞ j.rep) := by
  let := Fintype.ofEquiv _ e
  let := FusionCategory.center ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  have dim (Z : Center C) : fusionFPDim ℂ Z.1 = fusionFPDim ℂ Z := fpDim_center_underlying Z
  obtain ⟨b,⟨v⟩⟩ := central_simple h
  have db := (dim b.rep).symm.trans ((fusionFPDim_iso ℂ v).trans ((golden_iff h 1).mpr rfl))
  obtain ⟨j,dj,_,sq⟩ := golden_adjoint ℂ b db
  refine ⟨j,?_,(GrothendieckRing.of_eq_iff_iso ℂ).mp ?_⟩
  · have a := (dim j.rep).trans dj
    let := simple_of_fusionFPDim_lt_two ℂ (a.symm ▸ Real.goldenRatio_pos)
      (a.symm ▸ Real.goldenRatio_lt_two)
    obtain ⟨i,hi⟩ := e.surjective (SimpleClass.of j.rep.1)
    obtain ⟨w⟩ : Nonempty ((e i).rep ≅ j.rep.1) := by
      rw [hi]
      exact ⟨SimpleClass.repOfIso _⟩
    obtain rfl := (golden_iff h i).mp ((fusionFPDim_iso ℂ w).trans a)
    exact ⟨w.symm⟩
  · rwa [GrothendieckRing.of_biprod,GrothendieckRing.of_unit]

attribute [local instance] FusionCategory.center

/-- An eigenvalue on the central splitting detects the intrinsic monodromy
because the underlying trivalent Hom space is a line. -/
theorem trivalent_monodromy (j : SimpleClass (Center C)) (w : j.rep.1 ≅ (e 1).rep)
    (S : Fibonacci.Split j.rep) {t : ℂ}
    (ev : S.tr ≫ (doubleBraiding j.rep j.rep).hom = t • S.tr) :
    HasCentralMonodromy (e 1).rep t := by
  refine HasCentralMonodromy.of_iso ?_ w.symm
  let f : j.rep.1 ⟶ j.rep.1 ⊗ j.rep.1 := S.tr.f
  have nz : f ≠ 0 := by
    let := Simple.of_iso w
    intro h0
    have split : f ≫ S.mul.f = 𝟙 j.rep.1 := congrArg Center.Hom.f S.tr_mul
    exact id_nonzero j.rep.1 (by simpa [h0] using split.symm)
  have one : Module.finrank ℂ (j.rep.1 ⟶ j.rep.1 ⊗ j.rep.1) = 1 := by
    rw [(Linear.homCongr ℂ w (w ⊗ᵢ w)).finrank_eq]
    change categoryTable ℂ e 1 1 1 = 1
    rw [h]
    decide +kernel
  refine ⟨j.rep.2,fun g => ?_⟩
  obtain ⟨a,rfl⟩ := (finrank_eq_one_iff_of_nonzero' f nz).mp one g
  have ef : f ≫ (j.rep.2.β j.rep.1).hom ≫ (j.rep.2.β j.rep.1).hom = t • f :=
    congrArg Center.Hom.f ev
  rw [Linear.smul_comp,ef,smul_comm]

/-- The trivalent self-monodromy on the lift is a primitive fifth root.
Its inverse sum reads off the spherical dimension of the Fibonacci label. -/
theorem phase_relation (p : PivotalStructure C) (hs : p.IsSpherical) :
    ∃ t : ℂ, IsPrimitiveRoot t 5 ∧ HasCentralMonodromy (e 1).rep t ∧
      t^2 + pivotalDimension ℂ p (e 1).rep * t + 1 = 0 := by
  let := Fintype.ofEquiv _ e
  let := FusionCategory.center ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨j,⟨w⟩,⟨u⟩⟩ := central_fibonacci h
  have dim : fusionFPDim ℂ j.rep = φ := by
    rw [← fpDim_center_underlying, fusionFPDim_iso ℂ w,golden_iff h]
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  obtain ⟨t,prim,eq,ev⟩ := Fibonacci.Split.trivalent_phase r j dim u
  refine ⟨t,prim,?_,?_⟩
  · exact trivalent_monodromy h j w (Fibonacci.Split.ofIso u) ev
  · rw [centerDimension_eq_pivotalDimension p r ht] at eq
    have eq' : pivotalDimension ℂ p j.rep.1 = pivotalDimension ℂ p (e 1).rep :=
      congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (pivotalDimension_iso p w)
    rwa [eq'] at eq

/-- The scalar is an intrinsic fifth root, with both existence and uniqueness. -/
theorem intrinsic_phase :
    ∃! t : ℂ, IsPrimitiveRoot t 5 ∧ HasCentralMonodromy (e 1).rep t := by
  obtain ⟨p,hs⟩ := spherical_of_rank_four ((Nat.card_congr e.symm).trans (Nat.card_fin 4))
  obtain ⟨t,pt,m,_⟩ := phase_relation h p hs
  exact ⟨t,⟨pt,m⟩,fun _ ⟨_,w⟩ => monodromy_unique h w m⟩

end CatLib.RankFour.AdjointE8
