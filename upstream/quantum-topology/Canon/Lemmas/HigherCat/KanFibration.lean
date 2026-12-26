/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.HigherCat.Anodyne
public import Canon.Lemmas.HigherCat.DiscretePullback
public import Canon.Lemmas.HigherCat.HoPullbackLift
public import Canon.Lemmas.HigherCat.PathSpaceRetract

@[expose] public section
/-! # Kan fibrations and homotopy fibre products of Kan complexes -/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen Opposite

namespace HigherCat

variable {E X X' Y : SSet.{u}}

/-- Any two maps into the horn `Λ[1, i]`, which is the vertex `i` of `Δ[1]`, are equal. -/
theorem hornOne_hom_ext (i : Fin 2) (f g : Y ⟶ (Λ[1, i] : SSet.{u})) : f = g := by
  have key : ∀ (m : SimplexCategoryᵒᵖ) (s : (Λ[1, i] : SSet.{u}).obj m)
      (a : Fin (m.unop.len + 1)), SSet.stdSimplex.asOrderHom s.1 a = i := by
    intro m s a
    by_contra h
    refine s.2 (Set.eq_univ_of_forall fun c => ?_)
    have h2 : ∀ x y z : Fin 2, x ≠ y → z = x ∨ z = y := by decide
    rcases h2 _ _ c h with h' | h'
    · exact Or.inl ⟨a, h'.symm⟩
    · exact Or.inr h'
  ext m y
  apply Subtype.ext
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext a
  exact congrArg Fin.val ((key _ (f.app _ y) a).trans (key _ (g.app _ y) a).symm)

/-- The constant map at the vertex `i` of `Δ[1]` factors through the horn `Λ[1, i]`. -/
theorem exists_comp_hornOne_ι_eq_const (Y : SSet.{u}) (i : Fin 2) :
    ∃ c : Y ⟶ (Λ[1, i] : SSet.{u}),
      c ≫ Λ[1, i].ι = SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) := by
  have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases h2 i with rfl | rfl
  · refine ⟨SSet.stdSimplex.isTerminalObj₀.from Y ≫ SSet.horn.ι (0 : Fin 2) 1 (by decide), ?_⟩
    rw [Category.assoc, SSet.horn.ι_ι, SSet.stdSimplex.δ_one_eq_const, SSet.comp_const]
  · refine ⟨SSet.stdSimplex.isTerminalObj₀.from Y ≫ SSet.horn.ι (1 : Fin 2) 0 (by decide), ?_⟩
    rw [Category.assoc, SSet.horn.ι_ι, SSet.stdSimplex.δ_zero_eq_const, SSet.comp_const]

/-- The projection of `K ⊗ Λ[1, i]` to `K`, followed by the inclusion of `K` as the end `i` of the
cylinder `K ⊗ Δ[1]`, is the inclusion of `K ⊗ Λ[1, i]`. -/
theorem fst_comp_lift_id_const_eq_whiskerLeft_hornOne_ι (K : SSet.{u}) (i : Fin 2) :
    fst K (Λ[1, i] : SSet.{u}) ≫ lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) =
      K ◁ Λ[1, i].ι := by
  obtain ⟨c, hc⟩ := exists_comp_hornOne_ι_eq_const K i
  have h : snd K (Λ[1, i] : SSet.{u}) = fst K _ ≫ c := hornOne_hom_ext i _ _
  ext : 1
  · simp
  · rw [Category.assoc, lift_snd, SSet.comp_const, whiskerLeft_snd, h, Category.assoc, hc,
      SSet.comp_const]

/-- Covering a deformation. Let `p : E ⟶ X'` be a Kan fibration, `j : X ⟶ X'` a map with a
retraction `t`, and `D` a homotopy on `X'` that is the identity at the end `i` of the cylinder,
is `t ≫ j` at the other end `i'` and is constant on `X`. Then the base change `k` of `j` along `p`
is a weak homotopy equivalence: the homotopy `D` lifts to `E`, and its other end retracts `E`
onto the pullback. -/
theorem isWeakEquivalence_of_isPullback_of_deformation {p : E ⟶ X'} [Fibration p]
    {j : X ⟶ X'} {t : X' ⟶ X} (hjt : j ≫ t = 𝟙 X) {i i' : Fin 2} (hi : i ≠ i')
    (D : X' ⊗ Δ[1] ⟶ X')
    (hD₀ : lift (𝟙 X') (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ D = 𝟙 X')
    (hD₁ : lift (𝟙 X') (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i')) ≫ D = t ≫ j)
    (hDj : j ▷ Δ[1] ≫ D = fst X Δ[1] ≫ j)
    {F : SSet.{u}} {k : F ⟶ E} {q : F ⟶ X} (sq : IsPullback k q p j) :
    IsWeakEquivalence k := by
  have : Mono j := mono_of_mono_fac hjt
  have : Mono k := sq.mono_fst_of_mono
  obtain ⟨c, hc⟩ := exists_comp_hornOne_ι_eq_const E i
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) k (Λ[1, i].ι)
  have hlp : HasLiftingProperty sq₁₂.ι p :=
    SSet.anodyneExtensions_pushoutObjObjι sq₁₂ (SSet.anodyneExtensions.horn_ι i) _
      ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  have hp : ∀ v : Fin 2, lift (𝟙 E) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ p ▷ Δ[1] =
      p ≫ lift (𝟙 X') (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) := by
    intro v
    ext : 1 <;> simp [SSet.comp_const]
  have hk : ∀ v : Fin 2, lift (𝟙 F) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ k ▷ Δ[1] =
      k ≫ lift (𝟙 E) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) := by
    intro v
    ext : 1 <;> simp [SSet.comp_const]
  let top : sq₁₂.pt ⟶ E := sq₁₂.isPushout.desc (fst E _) (fst F Δ[1] ≫ k) (by simp)
  have hinl : sq₁₂.inl ≫ top = fst E _ := sq₁₂.isPushout.inl_desc _ _ _
  have hinr : sq₁₂.inr ≫ top = fst F Δ[1] ≫ k := sq₁₂.isPushout.inr_desc _ _ _
  have comm : CommSq top sq₁₂.ι p (p ▷ Δ[1] ≫ D) := by
    refine ⟨sq₁₂.hom_ext ?_ ?_⟩
    · rw [reassoc_of% hinl, sq₁₂.inl_ι_assoc]
      change _ = E ◁ Λ[1, i].ι ≫ _
      rw [← fst_comp_lift_id_const_eq_whiskerLeft_hornOne_ι, Category.assoc, reassoc_of% (hp i),
        hD₀, Category.comp_id]
    · rw [reassoc_of% hinr, sq₁₂.inr_ι_assoc]
      change _ = k ▷ Δ[1] ≫ _
      rw [← comp_whiskerRight_assoc, sq.w, comp_whiskerRight_assoc, hDj, whiskerRight_fst_assoc]
  let H : E ⊗ Δ[1] ⟶ E := comm.lift
  have hH₁ : sq₁₂.ι ≫ H = top := comm.fac_left
  have hH₂ : H ≫ p = p ▷ Δ[1] ≫ D := comm.fac_right
  have hH₀ : lift (𝟙 E) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H = 𝟙 E := by
    have h : lift (𝟙 E) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) =
        lift (𝟙 E) c ≫ sq₁₂.inl ≫ sq₁₂.ι := by
      rw [sq₁₂.inl_ι]
      change _ = _ ≫ E ◁ Λ[1, i].ι
      ext : 1
      · simp
      · rw [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc, hc]
    rw [h, Category.assoc, Category.assoc, hH₁, hinl, lift_fst]
  have hHk : k ▷ Δ[1] ≫ H = fst F Δ[1] ≫ k := by
    have h : k ▷ Δ[1] = sq₁₂.inr ≫ sq₁₂.ι := by
      rw [sq₁₂.inr_ι]
      rfl
    rw [h, Category.assoc, hH₁, hinr]
  let ρ : E ⟶ F := sq.lift (lift (𝟙 E) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i')) ≫ H)
    (p ≫ t) (by rw [Category.assoc, hH₂, reassoc_of% (hp i'), hD₁, Category.assoc])
  have hρk : ρ ≫ k = lift (𝟙 E) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i')) ≫ H :=
    sq.lift_fst _ _ _
  have hkρ : k ≫ ρ = 𝟙 F := by
    apply sq.hom_ext
    · rw [Category.assoc, hρk, ← reassoc_of% (hk i'), hHk, lift_fst_assoc, Category.id_comp]
    · rw [Category.assoc, sq.lift_snd, sq.w_assoc, hjt, Category.comp_id, Category.id_comp]
  refine isWeakEquivalence_of_homotopyInverse k ρ (by rw [hkρ]) ?_
  rw [hρk]
  have h2 : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  rcases h2 i i' hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine (HomotopyClass.mk_eq_of_homotopy
      { h := H, h₀ := hH₀, h₁ := rfl, rel := ?_ }).symm
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · refine HomotopyClass.mk_eq_of_homotopy
      { h := H, h₀ := rfl, h₁ := hH₀, rel := ?_ }
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

variable {A B : SSet.{u}}

/-- The deformation of the cylinder `A ⊗ Δ[1]` onto its end `0`, by the minimum map. -/
noncomputable def cylinderMin (A : SSet.{u}) : (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ A ⊗ Δ[1] :=
  lift (fst _ _ ≫ fst A Δ[1]) (lift (fst _ _ ≫ snd A Δ[1]) (snd (A ⊗ Δ[1]) Δ[1]) ≫ intervalMin)

/-- The deformation of the cylinder `A ⊗ Δ[1]` onto its end `1`, by the maximum map. -/
noncomputable def cylinderMax (A : SSet.{u}) : (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ A ⊗ Δ[1] :=
  lift (fst _ _ ≫ fst A Δ[1]) (lift (fst _ _ ≫ snd A Δ[1]) (snd (A ⊗ Δ[1]) Δ[1]) ≫ intervalMax)

/-- The restriction of a map out of `(A ⊗ Δ[1]) ⊗ Δ[1]` of the form used in `cylinderMin` and
`cylinderMax` to the end `v` of the outer cylinder. -/
theorem lift_id_const_comp_lift_fst_snd_snd (A : SSet.{u}) (v : Fin 2) :
    lift (𝟙 (A ⊗ Δ[1])) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫
        lift (fst _ _ ≫ snd A Δ[1]) (snd (A ⊗ Δ[1]) Δ[1]) =
      snd A Δ[1] ≫ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) := by
  ext : 1 <;> simp [SSet.comp_const]

/-- The restriction of a map out of `(A ⊗ Δ[1]) ⊗ Δ[1]` of the form used in `cylinderMin` and
`cylinderMax` to the cylinder on the end `v` of the inner cylinder. -/
theorem lift_id_const_whiskerRight_comp_lift_fst_snd_snd (A : SSet.{u}) (v : Fin 2) :
    lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ▷ Δ[1] ≫
        lift (fst _ _ ≫ snd A Δ[1]) (snd (A ⊗ Δ[1]) Δ[1]) =
      snd A Δ[1] ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) (𝟙 (Δ[1] : SSet.{u})) := by
  ext : 1 <;> simp [SSet.comp_const]

/-- The fibre of a Kan fibration over an end of a cylinder. Let `p : E ⟶ A ⊗ Δ[1]` be a Kan
fibration and `v` an end point of `Δ[1]`. The base change of the inclusion of `A` as the end `v`
of the cylinder is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_isPullback_cylinder_end {p : E ⟶ A ⊗ Δ[1]} [Fibration p] (v : Fin 2)
    {F : SSet.{u}} {k : F ⟶ E} {q : F ⟶ A}
    (sq : IsPullback k q p (lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)))) :
    IsWeakEquivalence k := by
  have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases h2 v with rfl | rfl
  · refine isWeakEquivalence_of_isPullback_of_deformation (t := fst A Δ[1]) (by simp) (i := 1)
      (i' := 0)
      (by decide) (cylinderMin A) ?_ ?_ ?_ sq
    · ext : 1
      · simp [cylinderMin]
      · rw [cylinderMin, Category.assoc, lift_snd,
          reassoc_of% (lift_id_const_comp_lift_fst_snd_snd A 1), lift_id_const_one_intervalMin,
          Category.comp_id, Category.id_comp]
    · ext : 1
      · simp [cylinderMin]
      · rw [cylinderMin, Category.assoc, lift_snd,
          reassoc_of% (lift_id_const_comp_lift_fst_snd_snd A 0),
          lift_id_const_zero_intervalMin, SSet.comp_const, Category.assoc, lift_snd,
          SSet.comp_const]
    · ext : 1
      · simp [cylinderMin]
      · rw [cylinderMin, Category.assoc, lift_snd,
          reassoc_of% (lift_id_const_whiskerRight_comp_lift_fst_snd_snd A 0),
          lift_const_zero_id_intervalMin, SSet.comp_const, Category.assoc, lift_snd,
          SSet.comp_const]
  · refine isWeakEquivalence_of_isPullback_of_deformation (t := fst A Δ[1]) (by simp) (i := 0)
      (i' := 1)
      (by decide) (cylinderMax A) ?_ ?_ ?_ sq
    · ext : 1
      · simp [cylinderMax]
      · rw [cylinderMax, Category.assoc, lift_snd,
          reassoc_of% (lift_id_const_comp_lift_fst_snd_snd A 0), lift_id_const_zero_intervalMax,
          Category.comp_id, Category.id_comp]
    · ext : 1
      · simp [cylinderMax]
      · rw [cylinderMax, Category.assoc, lift_snd,
          reassoc_of% (lift_id_const_comp_lift_fst_snd_snd A 1),
          lift_id_const_one_intervalMax, SSet.comp_const, Category.assoc, lift_snd,
          SSet.comp_const]
    · ext : 1
      · simp [cylinderMax]
      · rw [cylinderMax, Category.assoc, lift_snd,
          reassoc_of% (lift_id_const_whiskerRight_comp_lift_fst_snd_snd A 1),
          lift_const_one_id_intervalMax, SSet.comp_const, Category.assoc, lift_snd,
          SSet.comp_const]

/-- If `f ≫ g` and `g ≫ h` are weak homotopy equivalences, so is `g`. -/
theorem IsWeakEquivalence.of_comp_of_comp {X₀ X₁ X₂ X₃ : SSet.{u}} {f : X₀ ⟶ X₁} {g : X₁ ⟶ X₂}
    {h : X₂ ⟶ X₃} (hfg : IsWeakEquivalence (f ≫ g)) (hgh : IsWeakEquivalence (g ≫ h)) :
    IsWeakEquivalence g := by
  intro W _
  have h₁ := hfg W
  have h₂ := hgh W
  rw [HomotopyClass.precomp_comp] at h₁ h₂
  exact ⟨h₁.injective.of_comp, h₂.surjective.of_comp⟩

/-- The base change of a Kan fibration is a Kan fibration. -/
theorem fibration_of_isPullback {p : E ⟶ B} [Fibration p] {f : A ⟶ B} {F : SSet.{u}}
    {k : F ⟶ E} {q : F ⟶ A} (sq : IsPullback k q p f) : Fibration q :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.of_isPullback sq
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))

/-- Base changes of a Kan fibration `p` along two homotopic maps `f`, `f'` into its base: the
projection of one pullback to the total space of `p` is a weak homotopy equivalence exactly when
that of the other is. -/
theorem isWeakEquivalence_iff_of_isPullback_of_homotopy {p : E ⟶ B} [Fibration p] {f f' : A ⟶ B}
    (H : SSet.Homotopy f f') {F₁ F₂ : SSet.{u}} {k₁ : F₁ ⟶ E} {q₁ : F₁ ⟶ A} {k₂ : F₂ ⟶ E}
    {q₂ : F₂ ⟶ A} (sq₁ : IsPullback k₁ q₁ p f) (sq₂ : IsPullback k₂ q₂ p f') :
    IsWeakEquivalence k₁ ↔ IsWeakEquivalence k₂ := by
  have sqH := IsPullback.of_hasPullback p H.h
  have : Fibration (pullback.snd p H.h) := fibration_of_isPullback sqH
  let c₁ : F₁ ⟶ pullback p H.h :=
    pullback.lift k₁ (q₁ ≫ SSet.ι₀) (by rw [sq₁.w, Category.assoc, H.h₀])
  let c₂ : F₂ ⟶ pullback p H.h :=
    pullback.lift k₂ (q₂ ≫ SSet.ι₁) (by rw [sq₂.w, Category.assoc, H.h₁])
  have h₁ : c₁ ≫ pullback.fst p H.h = k₁ := pullback.lift_fst _ _ _
  have h₂ : c₂ ≫ pullback.fst p H.h = k₂ := pullback.lift_fst _ _ _
  have e₁ : IsWeakEquivalence c₁ := by
    refine isWeakEquivalence_of_isPullback_cylinder_end (p := pullback.snd p H.h) 0 (q := q₁) ?_
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) sqH
    have h : (lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) : A ⟶ A ⊗ Δ[1]) ≫ H.h =
        f := H.h₀
    rw [h₁, h]
    exact sq₁
  have e₂ : IsWeakEquivalence c₂ := by
    refine isWeakEquivalence_of_isPullback_cylinder_end (p := pullback.snd p H.h) 1 (q := q₂) ?_
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) sqH
    have h : (lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) : A ⟶ A ⊗ Δ[1]) ≫ H.h =
        f' := H.h₁
    rw [h₂, h]
    exact sq₂
  rw [← h₁, ← h₂]
  exact ⟨fun h => e₂.comp (e₁.of_comp_left h), fun h => e₁.comp (e₂.of_comp_left h)⟩

/-- Base changes of a Kan fibration `p` along two maps with the same homotopy class: the
projection of one pullback to the total space of `p` is a weak homotopy equivalence exactly when
that of the other is. -/
theorem isWeakEquivalence_iff_of_isPullback_of_homotopyClass_eq {p : E ⟶ B} [Fibration p]
    {f f' : A ⟶ B} (h : HomotopyClass.mk f = HomotopyClass.mk f') {F₁ F₂ : SSet.{u}}
    {k₁ : F₁ ⟶ E} {q₁ : F₁ ⟶ A} {k₂ : F₂ ⟶ E} {q₂ : F₂ ⟶ A} (sq₁ : IsPullback k₁ q₁ p f)
    (sq₂ : IsPullback k₂ q₂ p f') : IsWeakEquivalence k₁ ↔ IsWeakEquivalence k₂ := by
  have key : ∀ g g' : A ⟶ B,
      Relation.EqvGen (fun a b : A ⟶ B => Nonempty (SSet.Homotopy a b)) g g' →
      (IsWeakEquivalence (pullback.fst p g) ↔ IsWeakEquivalence (pullback.fst p g')) := by
    intro g g' hg
    induction hg with
    | rel a b hab =>
      obtain ⟨H⟩ := hab
      exact isWeakEquivalence_iff_of_isPullback_of_homotopy H (IsPullback.of_hasPullback p a)
        (IsPullback.of_hasPullback p b)
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have r₁ := isWeakEquivalence_iff_of_isPullback_of_homotopy (SSet.RelativeMorphism.Homotopy.refl _)
    sq₁ (IsPullback.of_hasPullback p f)
  have r₂ := isWeakEquivalence_iff_of_isPullback_of_homotopy (SSet.RelativeMorphism.Homotopy.refl _)
    sq₂ (IsPullback.of_hasPullback p f')
  exact r₁.trans ((key f f' (HomotopyClass.mk_eq_mk_iff.1 h)).trans r₂.symm)

/-- Base change of a homotopy equivalence along a Kan fibration. Let `p : E ⟶ B` be a Kan
fibration and `f : A ⟶ B` a map with a two-sided inverse `g` up to homotopy (in the generated
equivalence relation). Then the base change of `f` along `p`, the projection of the pullback
to `E`, is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_isPullback_of_homotopyInverse {p : E ⟶ B} [Fibration p] {f : A ⟶ B}
    (g : B ⟶ A) (hfg : HomotopyClass.mk (f ≫ g) = HomotopyClass.mk (𝟙 A))
    (hgf : HomotopyClass.mk (g ≫ f) = HomotopyClass.mk (𝟙 B)) {F : SSet.{u}} {k : F ⟶ E}
    {q : F ⟶ A} (sq : IsPullback k q p f) : IsWeakEquivalence k := by
  have : Fibration q := fibration_of_isPullback sq
  -- the base change of `g` along `q`
  have sq' := IsPullback.of_hasPullback q g
  have : Fibration (pullback.snd q g) := fibration_of_isPullback sq'
  -- the base change of `f` along that
  have sq'' := IsPullback.of_hasPullback (pullback.snd q g) f
  have h₁ : IsWeakEquivalence (pullback.fst q g ≫ k) :=
    (isWeakEquivalence_iff_of_isPullback_of_homotopyClass_eq hgf (sq'.paste_horiz sq)
      (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 E) p p (𝟙 B))).2 (isWeakEquivalence_id E)
  have h₂ : IsWeakEquivalence (pullback.fst (pullback.snd q g) f ≫ pullback.fst q g) :=
    (isWeakEquivalence_iff_of_isPullback_of_homotopyClass_eq hfg (sq''.paste_horiz sq')
      (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 F) q q (𝟙 A))).2 (isWeakEquivalence_id F)
  exact (IsWeakEquivalence.of_comp_of_comp h₂ h₁).of_comp_left h₁

/-! ### The path-space fibration and homotopy fibre products -/

variable {K K' Z : SSet.{u}}

/-- The map `∂Δ[1] ⊗ K ⟶ Z` that is `b₀` on the simplices over the vertex `0` of `∂Δ[1]` and
`b₁` on the simplices over the vertex `1`. -/
noncomputable def boundaryOneTensorDesc (b₀ b₁ : K ⟶ Z) : (∂Δ[1] : SSet.{u}) ⊗ K ⟶ Z where
  app n := ↾fun s => if SSet.stdSimplex.asOrderHom s.1.1 0 = 0 then b₀.app n s.2
    else b₁.app n s.2
  naturality n m θ := by
    ext s
    have hc : SSet.stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u}).map θ s.1).1 0 =
        SSet.stdSimplex.asOrderHom s.1.1 0 :=
      boundaryOne_asOrderHom_eq s.1 _ _
    have h₀ := NatTrans.naturality_apply b₀ θ s.2
    have h₁ := NatTrans.naturality_apply b₁ θ s.2
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    by_cases h : SSet.stdSimplex.asOrderHom s.1.1 0 = 0
    · rw [if_pos h]
      refine (if_pos (hc.trans h)).trans ?_
      exact h₀
    · rw [if_neg h]
      refine (if_neg (fun h' => h (hc.symm.trans h'))).trans ?_
      exact h₁

/-- `boundaryOneTensorDesc` is natural in `K`. -/
theorem whiskerLeft_boundaryOneTensorDesc (j : K' ⟶ K) (b₀ b₁ : K ⟶ Z) :
    (∂Δ[1] : SSet.{u}) ◁ j ≫ boundaryOneTensorDesc b₀ b₁ =
      boundaryOneTensorDesc (j ≫ b₀) (j ≫ b₁) :=
  rfl

/-- The constant simplex at the vertex `v` of `Δ[1]` takes the value `v`. -/
theorem asOrderHom_const_app (v : Fin 2) (n : SimplexCategoryᵒᵖ) (x : K.obj n)
    (a : Fin (n.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom
      ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) : K ⟶ (Δ[1] : SSet.{u})).app n x) a = v :=
  rfl

/-- The restriction of a map `L : Δ[1] ⊗ K ⟶ Z` to `∂Δ[1] ⊗ K` is given by the restrictions of
`L` to the two ends of the cylinder. -/
theorem boundary_ι_whiskerRight_comp (L : (Δ[1] : SSet.{u}) ⊗ K ⟶ Z) :
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ K ≫ L =
      boundaryOneTensorDesc (pathSpace.incl K 0 ≫ L) (pathSpace.incl K 1 ≫ L) := by
  ext n s
  have key : ∀ v : Fin 2, SSet.stdSimplex.asOrderHom s.1.1 0 = v →
      s.1.1 =
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) : K ⟶ (Δ[1] : SSet.{u})).app n s.2 := by
    intro v hv
    induction n using Opposite.rec with | _ n => ?_
    induction n using SimplexCategory.rec with | _ n => ?_
    ext a
    exact congrArg Fin.val ((boundaryOne_asOrderHom_eq s.1 a 0).trans hv)
  have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  change L.app n (s.1.1, s.2) = if SSet.stdSimplex.asOrderHom s.1.1 0 = 0 then
    L.app n ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : K ⟶ (Δ[1] : SSet.{u})).app n s.2, s.2)
    else
    L.app n ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : K ⟶ (Δ[1] : SSet.{u})).app n s.2, s.2)
  rcases h2 (SSet.stdSimplex.asOrderHom s.1.1 0) with h | h
  · rw [if_pos h, ← key 0 h]
  · rw [if_neg (by rw [h]; decide), ← key 1 h]

/-- A map `L : Δ[1] ⊗ K ⟶ Z` whose restriction to `∂Δ[1] ⊗ K` is `boundaryOneTensorDesc b₀ b₁`
restricts to `b₀` and `b₁` on the two ends of the cylinder. -/
theorem incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq {L : (Δ[1] : SSet.{u}) ⊗ K ⟶ Z}
    {b₀ b₁ : K ⟶ Z}
    (h : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ K ≫ L = boundaryOneTensorDesc b₀ b₁) :
    pathSpace.incl K 0 ≫ L = b₀ ∧ pathSpace.incl K 1 ≫ L = b₁ := by
  have mem : ∀ (v : Fin 2) (n : SimplexCategoryᵒᵖ) (x : K.obj n),
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) : K ⟶ (Δ[1] : SSet.{u})).app n x ∈
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj n := by
    intro v n x hs
    have h2 : ∀ v : Fin 2, ∃ w : Fin 2, w ≠ v := by decide
    obtain ⟨w, hw⟩ := h2 v
    obtain ⟨a, ha⟩ := hs w
    exact hw (ha.symm.trans (asOrderHom_const_app v n x a))
  constructor
  · ext n x
    have := congrArg (fun f => f.app n (⟨_, mem 0 n x⟩, x)) h
    exact this
  · ext n x
    have := congrArg (fun f => f.app n (⟨_, mem 1 n x⟩, x)) h
    exact this

/-- For a Kan complex `Z` the map `Z^{Δ[1]} ⟶ Z × Z` sending a path to its two end points is a
Kan fibration. -/
theorem fibration_lift_pathSpace_ev (Z : SSet.{u}) [SSet.KanComplex Z] :
    Fibration (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨m, ⟨k⟩⟩ := hj
  constructor
  intro a b sq
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (Λ[m + 1, k].ι)
  have han := SSet.anodyneExtensions_pushoutObjObjι sq₁₂ (SSet.anodyneExtensions.horn_ι k)
  have w₀ : a ≫ pathSpace.ev Z 0 = Λ[m + 1, k].ι ≫ b ≫ fst _ _ := by
    have := congrArg (fun f => f ≫ fst Z Z) sq.w
    simpa using this
  have w₁ : a ≫ pathSpace.ev Z 1 = Λ[m + 1, k].ι ≫ b ≫ snd _ _ := by
    have := congrArg (fun f => f ≫ snd Z Z) sq.w
    simpa using this
  let top : sq₁₂.pt ⟶ Z := sq₁₂.isPushout.desc (uncurry a)
    (boundaryOneTensorDesc (b ≫ fst _ _) (b ≫ snd _ _)) (by
      change (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ _ ≫ uncurry a =
        (∂Δ[1] : SSet.{u}) ◁ Λ[m + 1, k].ι ≫ _
      rw [boundary_ι_whiskerRight_comp, whiskerLeft_boundaryOneTensorDesc, ← pathSpace.comp_ev,
        ← pathSpace.comp_ev, w₀, w₁])
  have hinl : sq₁₂.inl ≫ top = uncurry a := sq₁₂.isPushout.inl_desc _ _ _
  have hinr : sq₁₂.inr ≫ top = boundaryOneTensorDesc (b ≫ fst _ _) (b ≫ snd _ _) :=
    sq₁₂.isPushout.inr_desc _ _ _
  obtain ⟨L, hL⟩ := exists_extension_of_anodyneExtensions han top
  have h₁ : (Δ[1] : SSet.{u}) ◁ Λ[m + 1, k].ι ≫ L = uncurry a := by
    have h : (Δ[1] : SSet.{u}) ◁ Λ[m + 1, k].ι = sq₁₂.inl ≫ sq₁₂.ι := by
      rw [sq₁₂.inl_ι]
      rfl
    rw [h, Category.assoc, hL, hinl]
  have h₂ : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ _ ≫ L =
      boundaryOneTensorDesc (b ≫ fst _ _) (b ≫ snd _ _) := by
    have h : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ (Δ[m + 1] : SSet.{u}) =
        sq₁₂.inr ≫ sq₁₂.ι := by
      rw [sq₁₂.inr_ι]
      rfl
    rw [h, Category.assoc, hL, hinr]
  obtain ⟨e₀, e₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq h₂
  refine ⟨⟨{ l := curry L, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, h₁]
  · ext : 1
    · rw [Category.assoc, lift_fst, pathSpace.comp_ev, uncurry_curry, e₀]
    · rw [Category.assoc, lift_snd, pathSpace.comp_ev, uncurry_curry, e₁]

variable {X Y X' Y' : SSet.{u}}

/-- The projection of a product to its first factor is a Kan fibration when the second factor is
a Kan complex. -/
theorem fibration_fst (X Y : SSet.{u}) [SSet.KanComplex Y] : Fibration (fst X Y) := by
  have : Fibration (terminalIsTerminal.from Y) := (inferInstance : Fibration (terminal.from Y))
  exact fibration_of_isPullback
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct X Y) terminalIsTerminal).flip

/-- The projection of a product to its second factor is a Kan fibration when the first factor is
a Kan complex. -/
theorem fibration_snd (X Y : SSet.{u}) [SSet.KanComplex X] : Fibration (snd X Y) := by
  have : Fibration (terminalIsTerminal.from X) := (inferInstance : Fibration (terminal.from X))
  exact fibration_of_isPullback
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct X Y) terminalIsTerminal)

/-- The projection of the homotopy fibre product of `f : X ⟶ Z` and `g : Y ⟶ Z` to `X × Y` is a
Kan fibration when `Z` is a Kan complex. -/
theorem fibration_hoPullback_fst_snd (f : X ⟶ Z) (g : Y ⟶ Z) [SSet.KanComplex Z] :
    Fibration (lift (hoPullback.fst f g) (hoPullback.snd f g)) := by
  have := fibration_lift_pathSpace_ev Z
  have h : lift (hoPullback.fst f g) (hoPullback.snd f g) =
      pullback.fst (lift (fst X Y ≫ f) (snd X Y ≫ g))
        (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)) := by
    ext : 1
    · rw [lift_fst]; rfl
    · rw [lift_snd]; rfl
  rw [h]
  exact fibration_of_isPullback (IsPullback.of_hasPullback _ _).flip

/-- The projection of the homotopy fibre product of `f : X ⟶ Z` and `g : Y ⟶ Z` to `X` is a Kan
fibration when `Y` and `Z` are Kan complexes. -/
theorem fibration_hoPullback_fst (f : X ⟶ Z) (g : Y ⟶ Z) [SSet.KanComplex Y]
    [SSet.KanComplex Z] : Fibration (hoPullback.fst f g) := by
  have := fibration_hoPullback_fst_snd f g
  have := fibration_fst X Y
  have h : hoPullback.fst f g = lift (hoPullback.fst f g) (hoPullback.snd f g) ≫ fst X Y := by
    rw [lift_fst]
  rw [h]
  infer_instance

/-- The projection of the homotopy fibre product of `f : X ⟶ Z` and `g : Y ⟶ Z` to `Y` is a Kan
fibration when `X` and `Z` are Kan complexes. -/
theorem fibration_hoPullback_snd (f : X ⟶ Z) (g : Y ⟶ Z) [SSet.KanComplex X]
    [SSet.KanComplex Z] : Fibration (hoPullback.snd f g) := by
  have := fibration_hoPullback_fst_snd f g
  have := fibration_snd X Y
  have h : hoPullback.snd f g = lift (hoPullback.fst f g) (hoPullback.snd f g) ≫ snd X Y := by
    rw [lift_snd]
  rw [h]
  infer_instance

/-- The homotopy fibre product of maps between Kan complexes is a Kan complex. -/
theorem kanComplex_hoPullback (f : X ⟶ Z) (g : Y ⟶ Z) [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] : SSet.KanComplex (hoPullback f g) := by
  have := fibration_hoPullback_fst f g
  exact isFibrant_of_fibration (hoPullback.fst f g)

/-- The product of two Kan complexes is a Kan complex. -/
theorem kanComplex_tensor (X Y : SSet.{u}) [SSet.KanComplex X] [SSet.KanComplex Y] :
    SSet.KanComplex (X ⊗ Y) := by
  have := fibration_fst X Y
  exact isFibrant_of_fibration (fst X Y)

/-- The homotopy fibre product of `a ≫ f` and `g` is the pullback along `a` of the homotopy
fibre product of `f` and `g`. -/
theorem isPullback_hoPullback_map_fst (a : X' ⟶ X) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (hoPullback.map (f := a ≫ f) (g := g) (f' := f) (g' := g) a (𝟙 Y) (𝟙 Z)
        (by simp) (by simp))
      (hoPullback.fst (a ≫ f) g) (hoPullback.fst f g) a := by
  refine ⟨⟨hoPullback.map_fst _ _ _ _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => hoPullback.mk s.snd (s.fst ≫ hoPullback.snd f g) (s.fst ≫ hoPullback.path f g)
      (by rw [← Category.assoc, ← s.condition, Category.assoc, hoPullback.condition₀,
        Category.assoc])
      (by rw [Category.assoc, hoPullback.condition₁, Category.assoc])) ?_ ?_ ?_⟩⟩
  · intro s
    apply hoPullback.hom_ext
    · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, s.condition]
    · rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc, Category.comp_id]
    · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc,
        (ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id]
  · intro s
    exact hoPullback.mk_fst _ _ _ _ _
  · intro s m h₁ h₂
    apply hoPullback.hom_ext
    · rw [hoPullback.mk_fst]
      exact h₂
    · rw [hoPullback.mk_snd, ← h₁, Category.assoc, hoPullback.map_snd, Category.comp_id]
    · rw [hoPullback.mk_path, ← h₁, Category.assoc, hoPullback.map_path,
        (ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id]

/-- Invariance of the homotopy fibre product in its first variable. Let `a : X' ⟶ X` be a weak
homotopy equivalence between Kan complexes, and let `f : X ⟶ Z` and `g : Y ⟶ Z` be maps with
`Y` and `Z` Kan complexes. Then the induced map from the homotopy fibre product of `a ≫ f` and
`g` to that of `f` and `g` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_hoPullback_map_fst {a : X' ⟶ X} (ha : IsWeakEquivalence a)
    (f : X ⟶ Z) (g : Y ⟶ Z) [SSet.KanComplex X'] [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] :
    IsWeakEquivalence (hoPullback.map (f := a ≫ f) (g := g) (f' := f) (g' := g) a (𝟙 Y) (𝟙 Z)
      (by simp) (by simp)) := by
  obtain ⟨b, hab, hba⟩ := ha.exists_homotopyInverse
  have := fibration_hoPullback_fst f g
  exact isWeakEquivalence_of_isPullback_of_homotopyInverse b hab hba
    (isPullback_hoPullback_map_fst a f g)

/-- The homotopy fibre product of `f` and `b ≫ g` is the pullback along `b` of the homotopy
fibre product of `f` and `g`. -/
theorem isPullback_hoPullback_map_snd (b : Y' ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (hoPullback.map (f := f) (g := b ≫ g) (f' := f) (g' := g) (𝟙 X) b (𝟙 Z)
        (by simp) (by simp))
      (hoPullback.snd f (b ≫ g)) (hoPullback.snd f g) b := by
  refine ⟨⟨hoPullback.map_snd _ _ _ _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => hoPullback.mk (s.fst ≫ hoPullback.fst f g) s.snd (s.fst ≫ hoPullback.path f g)
      (by rw [Category.assoc, hoPullback.condition₀, Category.assoc])
      (by rw [← Category.assoc, ← s.condition, Category.assoc, hoPullback.condition₁,
        Category.assoc])) ?_ ?_ ?_⟩⟩
  · intro s
    apply hoPullback.hom_ext
    · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, Category.comp_id]
    · rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc, s.condition]
    · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc,
        (ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id]
  · intro s
    exact hoPullback.mk_snd _ _ _ _ _
  · intro s m h₁ h₂
    apply hoPullback.hom_ext
    · rw [hoPullback.mk_fst, ← h₁, Category.assoc, hoPullback.map_fst, Category.comp_id]
    · rw [hoPullback.mk_snd]
      exact h₂
    · rw [hoPullback.mk_path, ← h₁, Category.assoc, hoPullback.map_path,
        (ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id]

/-! ### Homotopy fibres over the two end points of a path -/

end HigherCat
