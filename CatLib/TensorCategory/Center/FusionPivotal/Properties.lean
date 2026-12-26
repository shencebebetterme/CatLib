/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.DrinfeldCenter.FusionPivotal.
-/
module
/-
The Müger centre of the Drinfeld centre of a fusion category is trivial; the centre of a
spherical fusion category of nonzero dimension is modular, of dimension the square, with Gauss
sums the dimension of the category.
-/
public import CatLib.TensorCategory.Center.Averaging.InductionDimension.Properties
public import CatLib.TensorCategory.Center.Averaging.TwistTrace
public import CatLib.TensorCategory.Center.FusionPivotal
public import CatLib.TensorCategory.Center.TwistKink
public import CatLib.CategoryTheory.Semisimple.Fusion.Properties
public import CatLib.TensorCategory.LocallyFinite.Properties
public import CatLib.TensorCategory.GaussSum.Properties

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # The Müger centre of the Drinfeld centre of a fusion category -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
open CatLib.ChosenPivotal (pivotalIso pivotalIso_naturality)

universe w v u

namespace CatLib.TensorCategory

namespace DrinfeldCenter

/-! ### Gauss sums -/

section Gauss

attribute [local instance] CatLib.TensorCategory.centerPreadditive CatLib.TensorCategory.centerLinear
  ChosenPivotal.leftDualPairing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [HasFiniteBiproducts C] {ι : Type*} [Fintype ι] {X : ι → C}

/-- The induction of an object `V` of `C` to the Drinfeld centre, for a finite split semisimple
family `X` of `C`: the object `⨁ᵢ (X i)ᘁ ⊗ V ⊗ X i` with the half-braiding
`CenterInduction.halfBraiding`, as an object of `DrinfeldCenter C`. -/
noncomputable def induction (h : CenterInduction.IsSplitSemisimple k X) (V : C) :
    DrinfeldCenter C :=
  mk (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)
    (CenterInduction.halfBraiding (fun i => ((X i)ᘁ : C)) V h)

variable (k) [PivotalStructure C]

/-- **Twisted dimension count for the Drinfeld centre.** Let `φ` be a natural endomorphism of
the identity functor of the Drinfeld centre of `C`, a fusion category itself, and `X` a finite
split semisimple family of `C`. The sum over the classes of simple objects `Y` of the centre of
the scalar of `φ` on `Y` times `d(Y)²` is the sum over `i` of `d(X i)` times the trace of `φ` on
the induction of `X i` to the centre. -/
theorem finsum_endScalar_app_mul_sq_scalarDim [IsAlgClosed k]
    (hZ : AdmitsFusion k (DrinfeldCenter C))
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (φ : 𝟭 (DrinfeldCenter C) ⟶ 𝟭 (DrinfeldCenter C)) :
    ∑ᶠ a : SimpleClass (DrinfeldCenter C),
        endScalar k (φ.app a.rep) * ChosenPivotal.scalarRightDim k a.rep ^ 2 =
      ∑ i, ChosenPivotal.scalarRightDim k (X i) *
        ChosenPivotal.scalarRightTrace k (φ.app (induction h (X i))) := by
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_admits k (DrinfeldCenter C)
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hY := isSplitSemisimple_out k hZ
  have hY0 : ∀ a : SimpleClass (DrinfeldCenter C), 𝟙 a.rep ≠ 0 := fun a =>
    SimpleClass.id_out_ne_zero a
  have hbij : ∀ a : SimpleClass (DrinfeldCenter C),
      Function.Bijective (algebraMap k (End a.rep)) := fun a =>
    AdmitsLocallyFinite.bijective_algebraMap_end k a.rep
  have key := CenterInduction.sum_mul_sq_scalarDim_center (k := k) hunit h h0
    (fun a : SimpleClass (DrinfeldCenter C) => a.rep) hY hY0
    (fun a => endScalar k (φ.app a.rep))
    (fun i => (forget C).map (φ.app (induction h (X i))))
    (fun i E s => by
      have h1 : ∀ (a : SimpleClass (DrinfeldCenter C)) (T : DrinfeldCenter C) (ιs : a.rep ⟶ T)
          (πs : T ⟶ a.rep), ιs ≫ πs = 𝟙 _ →
          ιs ≫ φ.app T ≫ πs = endScalar k (φ.app a.rep) • 𝟙 a.rep := by
        intro a T ιs πs hιπ
        have hn := φ.naturality ιs
        simp only [Functor.id_map, Functor.id_obj] at hn
        rw [← Category.assoc, hn, Category.assoc, hιπ, Category.comp_id]
        exact (endScalar_smul_id_eq (hbij a) _).symm
      exact (congrArg (fun f => (forget C).map f)
        (h1 (E.idx s) (induction h (X i)) (E.ι s) (E.π s) (E.ι_π s))).trans
          (forget_map_smul k _ _))
  calc
    _ = ∑ a : SimpleClass (DrinfeldCenter C), endScalar k (φ.app a.rep) *
          ChosenPivotal.scalarRightDim k ((forget C).obj a.rep) ^ 2 :=
      Finset.sum_congr rfl fun a _ => by rw [scalarDim_eq_forget]
    _ = _ := key
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [scalarTrace_eq_forget]

omit [RigidCategory C] [HasFiniteBiproducts C] in
/-- In a pivotal category with a finite split semisimple family `X`, the sum over `i` of
`d(X i)` times the dimension of the space of morphisms from `X i` to the unit object is `1`. -/
theorem sum_scalarDim_mul_finrank_hom_unit [RightRigidCategory C] [PivotalStructure C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0) :
    ∑ i, ChosenPivotal.scalarRightDim k (X i) * (Module.finrank k (X i ⟶ 𝟙_ C) : k) = 1 := by
  obtain ⟨D⟩ := h.decomp (𝟙_ C)
  have key := D.cyclic_id_eq_sum_finrank_smul h.orth h.scalar h0
    (fun (A : C) (f : A ⟶ A) => ChosenPivotal.scalarRightTrace k f)
    (ChosenPivotal.scalarRightTrace_zero k)
    (fun _ f g => ChosenPivotal.scalarRightTrace_add k hunit f g)
    (fun _ _ f g => ChosenPivotal.scalarRightTrace_comp_comm k f g)
  rw [← ChosenPivotal.scalarRightDim_unit k hunit, ChosenPivotal.scalarRightDim_eq_scalarRightTrace_id, key]
  exact Finset.sum_congr rfl fun i _ => by
    rw [nsmul_eq_mul, mul_comm, ChosenPivotal.scalarRightDim_eq_scalarRightTrace_id]

/-- **The trace of the twist on an induction.** The scalar trace of the twist of the centre on
the induction of `V` is the scalar of the closure of the half-braiding `T ⊗ T ⟶ T ⊗ T` of the
underlying object `T` on both strands, the right one to the right and the left one to the
left. -/
theorem scalarTrace_pivotalTwist_hom_app_induction
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (V : C) (c : k)
    (hkink : Pivotal.leftTrace (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)
        ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
        (Pivotal.rightPartialTrace (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)
          ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
          (CenterInduction.sigma (fun i => ((X i)ᘁ : C)) V h
            (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)
            ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C))) = c • 𝟙 (𝟙_ C)) :
    ChosenPivotal.scalarRightTrace k ((pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality).hom.app (induction h V)) =
      c := by
  rw [scalarTrace_eq_forget, ChosenPivotal.scalarRightTrace, ChosenPivotal.rightTrace_eq,
    forget_map_pivotalTwist_hom_app]
  refine Eq.trans (congrArg (endScalar k) hkink) ?_
  exact endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hunit) c

/-- **The trace of the inverse twist on an induction.** In a spherical category, the scalar
trace of the inverse of the twist of the centre on the induction of `V` is the scalar of the
closure of the inverse half-braiding `T ⊗ T ⟶ T ⊗ T` of the underlying object `T` on both
strands, the left one to the left and the right one to the right. -/
theorem scalarTrace_pivotalTwist_inv_app_induction [TraceSpherical C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (V : C) (c : k)
    (hkink : Pivotal.rightTrace (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)
        ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
        (Pivotal.leftPartialTrace (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)
          ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
          (CenterInduction.tau (fun i => ((X i)ᘁ : C)) V h
            ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
            (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V))) = c • 𝟙 (𝟙_ C)) :
    ChosenPivotal.scalarRightTrace k ((pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality).inv.app (induction h V)) =
      c := by
  have htau : (halfBraiding (induction h V) ((forget C).obj (induction h V))).inv =
      CenterInduction.tau (fun i => ((X i)ᘁ : C)) V h
        ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
        (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V) := by
    have hσ : (halfBraiding (induction h V) ((forget C).obj (induction h V))).hom =
        CenterInduction.sigma (fun i => ((X i)ᘁ : C)) V h
          (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)
          ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C) := rfl
    have hστ := CenterInduction.sigma_tau (fun i => ((X i)ᘁ : C)) V h
      ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
      (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)
      ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
    rw [← hσ] at hστ
    exact ((Iso.hom_comp_eq_id _).1 hστ).symm
  rw [scalarTrace_eq_forget, ChosenPivotal.scalarRightTrace, ← ChosenPivotal.trace_eq,
    ChosenPivotal.leftTrace_eq, forget_map_pivotalTwist_inv_app, htau]
  refine Eq.trans (congrArg (endScalar k) hkink) ?_
  exact endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hunit) c

variable [IsAlgClosed k] [TraceSpherical C]

/-- **The Gauss sum `τ⁺` of the Drinfeld centre.** For a finite split semisimple family `X` of
a spherical category `C` whose Drinfeld centre is a fusion category, the Gauss sum
`∑ θ_Y d(Y)²` of the centre, for the twist of the pivotal structure inherited from `C`, is the
sum over `i` of `d(X i)` times the trace of the twist on the induction of `X i` to the
centre. -/
theorem gaussSum_pivotalTwist_one_eq_sum (hZ : AdmitsFusion k (DrinfeldCenter C))
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0) :
    gaussSumAux k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) 1 =
      ∑ i, ChosenPivotal.scalarRightDim k (X i) * ChosenPivotal.scalarRightTrace k
        ((pivotalTwist (DrinfeldCenter C)
          pivotalIso pivotalIso_naturality).hom.app (induction h (X i))) := by
  rw [← finsum_endScalar_app_mul_sq_scalarDim k hZ hunit h h0 (pivotalTwist (DrinfeldCenter C)
    pivotalIso pivotalIso_naturality).hom]
  unfold gaussSumAux
  refine finsum_congr fun a => ?_
  rw [ribbonScalarDim_pivotalTwist, Units.val_one, zpow_one]
  rfl

/-- **The Gauss sum `τ⁻` of the Drinfeld centre.** For a finite split semisimple family `X` of
a spherical category `C` whose Drinfeld centre is a fusion category, the Gauss sum
`∑ θ_Y⁻¹ d(Y)²` of the centre, for the twist of the pivotal structure inherited from `C`, is
the sum over `i` of `d(X i)` times the trace of the inverse twist on the induction of `X i` to
the centre. -/
theorem gaussSum_pivotalTwist_neg_one_eq_sum (hZ : AdmitsFusion k (DrinfeldCenter C))
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0) :
    gaussSumAux k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) (-1) =
      ∑ i, ChosenPivotal.scalarRightDim k (X i) * ChosenPivotal.scalarRightTrace k
        ((pivotalTwist (DrinfeldCenter C)
          pivotalIso pivotalIso_naturality).inv.app (induction h (X i))) := by
  rw [← finsum_endScalar_app_mul_sq_scalarDim k hZ hunit h h0 (pivotalTwist (DrinfeldCenter C)
    pivotalIso pivotalIso_naturality).inv]
  unfold gaussSumAux
  refine finsum_congr fun a => ?_
  rw [ribbonScalarDim_pivotalTwist, Units.val_neg, Units.val_one, zpow_neg_one]
  congr 1
  have hb : Function.Bijective (algebraMap k (End a.rep)) :=
    AdmitsLocallyFinite.bijective_algebraMap_end k a.rep
  have h1 : twistScalar k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) a.rep *
      endScalar k ((pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality).inv.app a.rep) = 1 := by
    rw [twistScalar, ← endScalar_comp hb, Iso.hom_inv_id_app]
    exact endScalar_id k (SimpleClass.id_out_ne_zero a)
  exact inv_eq_of_mul_eq_one_right h1

/-- **The Gauss sum `τ⁺` of the Drinfeld centre from the traces of the twist on inductions.**
If the trace of the twist of the centre on the induction of each member `X i` of a finite split
semisimple family is `dim Hom(X i, 𝟙) · D`, then the Gauss sum `τ⁺` of the centre is `D`. -/
theorem gaussSum_pivotalTwist_one_eq_of_scalarTrace (hZ : AdmitsFusion k (DrinfeldCenter C))
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (D : k)
    (htr : ∀ i, ChosenPivotal.scalarRightTrace k
        ((pivotalTwist (DrinfeldCenter C)
          pivotalIso pivotalIso_naturality).hom.app (induction h (X i))) =
      (Module.finrank k (X i ⟶ 𝟙_ C) : k) * D) :
    gaussSumAux k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) 1 = D := by
  rw [gaussSum_pivotalTwist_one_eq_sum k hZ hunit h h0]
  calc
    _ = (∑ i, ChosenPivotal.scalarRightDim k (X i) * (Module.finrank k (X i ⟶ 𝟙_ C) : k)) * D := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [htr, mul_assoc]
    _ = D := by rw [sum_scalarDim_mul_finrank_hom_unit k hunit h h0, one_mul]

/-- **The Gauss sum `τ⁻` of the Drinfeld centre from the traces of the inverse twist on
inductions.** If the trace of the inverse twist of the centre on the induction of each member
`X i` of a finite split semisimple family is `dim Hom(X i, 𝟙) · D`, then the Gauss sum `τ⁻` of
the centre is `D`. -/
theorem gaussSum_pivotalTwist_neg_one_eq_of_scalarTrace (hZ : AdmitsFusion k (DrinfeldCenter C))
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (D : k)
    (htr : ∀ i, ChosenPivotal.scalarRightTrace k
        ((pivotalTwist (DrinfeldCenter C)
          pivotalIso pivotalIso_naturality).inv.app (induction h (X i))) =
      (Module.finrank k (X i ⟶ 𝟙_ C) : k) * D) :
    gaussSumAux k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) (-1) = D := by
  rw [gaussSum_pivotalTwist_neg_one_eq_sum k hZ hunit h h0]
  calc
    _ = (∑ i, ChosenPivotal.scalarRightDim k (X i) * (Module.finrank k (X i ⟶ 𝟙_ C) : k)) * D := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [htr, mul_assoc]
    _ = D := by rw [sum_scalarDim_mul_finrank_hom_unit k hunit h h0, one_mul]

end Gauss

section GaussValue

attribute [local instance] CatLib.TensorCategory.centerPreadditive CatLib.TensorCategory.centerLinear
  ChosenPivotal.leftDualPairing

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- For an exact pairing `(V, V')`, morphisms from the unit object to `V'` and morphisms from
`V` to the unit object form spaces of the same dimension. -/
theorem finrank_unit_hom_eq_finrank_hom_unit [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (V V' : C) [ExactPairing V V'] :
    Module.finrank k (𝟙_ C ⟶ V') = Module.finrank k (V ⟶ 𝟙_ C) := by
  rw [← (Linear.homCongr k (Iso.refl (𝟙_ C)) (λ_ V')).finrank_eq,
    ← (tensorRightHomLinearEquiv (k := k) (𝟙_ C) V V' (𝟙_ C)).finrank_eq]
  exact (Linear.homCongr k (λ_ V) (Iso.refl _)).finrank_eq

variable [RigidCategory C] [PivotalStructure C] {ι : Type*} [Fintype ι] (X : ι → C)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] in
/-- A combination of the left traces of the identities of a family, with coefficients
`f · d(X j)`, is `f · ∑ d(X j)²` times the identity of the unit object. -/
theorem sum_smul_leftTrace_id [RightRigidCategory C] [PivotalStructure C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (f : k) :
    ∑ j, (f * ChosenPivotal.scalarRightDim k (X j)) •
        Pivotal.leftTrace (X j) ((X j)ᘁ : C) (𝟙 (X j)) =
      (f * ∑ j, ChosenPivotal.scalarRightDim k (X j) ^ 2) • 𝟙 (𝟙_ C) := by
  rw [Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ChosenPivotal.rightTrace_leftDualPairing_id k hunit, smul_smul, mul_assoc, sq]

variable [IsAlgClosed k] [TraceSpherical C]

/-- **The Gauss sum `τ⁺` of the Drinfeld centre of a spherical fusion category.** Let `C` be a
spherical fusion category of nonzero dimension over an algebraically closed field. The Gauss
sum `∑ θ_Y d(Y)²` of the Drinfeld centre of `C`, over the classes of its simple objects and for
the twist of the pivotal structure inherited from `C`, is the dimension of `C` (Müger,
Theorem 1.2 (vi)). -/
theorem gaussSum_pivotalTwist_one (hC : AdmitsFusion k C)
    (hdim : ChosenPivotal.categoryDim k (fun a : SimpleClass C => a.rep) ≠ 0) :
    gaussSum k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) 1 =
      ChosenPivotal.categoryDim k (fun a : SimpleClass C => a.rep) := by
  have hZ : AdmitsFusion k (DrinfeldCenter C) := isFusion_of_isFusion k hC hdim
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have := AdmitsLocallyFinite.hasFiniteBiproducts k C
  have h := isSplitSemisimple_out k hC
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := AdmitsTensor.unit_scalars (k := k) (C := C)
  have h0 : ∀ i : SimpleClass C, 𝟙 i.rep ≠ 0 := fun i => SimpleClass.id_out_ne_zero i
  rw [gaussSum, ite_eq_left (isModular_pivotalTwist k hC hdim).1]
  refine gaussSum_pivotalTwist_one_eq_of_scalarTrace k hZ hunit h h0 _ fun i => ?_
  refine scalarTrace_pivotalTwist_hom_app_induction k hunit h i.rep _ ?_
  have : Module.Finite k (i.rep ⟶ 𝟙_ C) := AdmitsLocallyFinite.finite_hom _ _
  rw [CenterInduction.leftTrace_rightPartialTrace_sigma
      (fun j : SimpleClass C => ((j.rep)ᘁ : C)) i.rep ((i.rep)ᘁ : C) h _ h0
      (CenterInduction.matesAgree_inj _ i.rep) (CenterInduction.matesAgree_prj _ i.rep)
      (fun j => ChosenPivotal.scalarRightDim k j.rep)
      (fun j => ChosenPivotal.leftTrace_leftDualPairing_id_of_isSpherical k hunit j.rep),
    sum_smul_leftTrace_id k _ hunit]
  unfold ChosenPivotal.categoryDim
  rw [finsum_eq_sum_of_fintype]

/-- **The Gauss sum `τ⁻` of the Drinfeld centre of a spherical fusion category.** Let `C` be a
spherical fusion category of nonzero dimension over an algebraically closed field. The Gauss
sum `∑ θ_Y⁻¹ d(Y)²` of the Drinfeld centre of `C`, over the classes of its simple objects and
for the twist of the pivotal structure inherited from `C`, is the dimension of `C` (Müger,
Theorem 1.2 (vi)). -/
theorem gaussSum_pivotalTwist_neg_one (hC : AdmitsFusion k C)
    (hdim : ChosenPivotal.categoryDim k (fun a : SimpleClass C => a.rep) ≠ 0) :
    gaussSum k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) (-1) =
      ChosenPivotal.categoryDim k (fun a : SimpleClass C => a.rep) := by
  have hZ : AdmitsFusion k (DrinfeldCenter C) := isFusion_of_isFusion k hC hdim
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have := AdmitsLocallyFinite.hasFiniteBiproducts k C
  have h := isSplitSemisimple_out k hC
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := AdmitsTensor.unit_scalars (k := k) (C := C)
  have h0 : ∀ i : SimpleClass C, 𝟙 i.rep ≠ 0 := fun i => SimpleClass.id_out_ne_zero i
  rw [gaussSum, ite_eq_left (isModular_pivotalTwist k hC hdim).1]
  refine gaussSum_pivotalTwist_neg_one_eq_of_scalarTrace k hZ hunit h h0 _ fun i => ?_
  refine scalarTrace_pivotalTwist_inv_app_induction k hunit h i.rep _ ?_
  have : Module.Finite k (𝟙_ C ⟶ ((i.rep)ᘁ : C)) := AdmitsLocallyFinite.finite_hom _ _
  rw [CenterInduction.rightTrace_leftPartialTrace_tau
      (fun j : SimpleClass C => ((j.rep)ᘁ : C)) i.rep ((i.rep)ᘁ : C) h _ h0
      (CenterInduction.matesAgree_inj _ i.rep) (CenterInduction.matesAgree_prj _ i.rep)
      (fun j => ChosenPivotal.scalarRightDim k j.rep)
      (fun j => ChosenPivotal.leftTrace_leftDualPairing_id_of_isSpherical k hunit j.rep),
    sum_smul_leftTrace_id k _ hunit,
    finrank_unit_hom_eq_finrank_hom_unit k i.rep ((i.rep)ᘁ : C)]
  unfold ChosenPivotal.categoryDim
  rw [finsum_eq_sum_of_fintype]

end GaussValue

end DrinfeldCenter

end CatLib.TensorCategory
