/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Fibre functors of the representations of a finite group.
-/
public import CatLib.CategoryTheory.RetractFamily.NatTrans
public import CatLib.TwoCategory.EmergentFermions.Supergroup.SuperVector

@[expose] public section
/-!
# Fibre functors of the representations of a finite group

Over an algebraically closed field of characteristic zero, two fibre functors of the representations
of a finite group are isomorphic, with values in vector spaces or, if the exchange of tensor factors
is signed by a central element, in super vector spaces.

## Main results

* `CatLib.HigherCategory.EmergentFermions.exists_monoidal_iso_space`: fibre functors are isomorphic to the
  forgetful functor.
* `CatLib.HigherCategory.EmergentFermions.exists_superSpace`: super vector spaces have underlying vector
  spaces, on which the fibre functors are the forgetful functor.
* `CatLib.HigherCategory.EmergentFermions.exists_monoidal_iso_of_superBraiding`: super fibre functors are
  isomorphic.
-/

open CategoryTheory MonoidalCategory TensorProduct Functor.LaxMonoidal CatLib.TensorCategory CatLib.TwoCategory

universe u

namespace CatLib.HigherCategory.EmergentFermions

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type u} [Group G] [Finite G]

/-- **Fibre functors of the representations of a finite group** are isomorphic to the forgetful
functor. -/
theorem exists_monoidal_iso_space (F : FDRep k G ⥤ ModuleCat.{u} k) [F.Monoidal] [F.Additive]
    [F.Linear k] [F.PreservesMonomorphisms] [F.PreservesEpimorphisms]
    [∀ X, Module.Finite k (F.obj X)]
    (hF : ∀ X Y, μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X) :
    ∃ e : F ≅ space k G, NatTrans.IsMonoidal e.hom := by
  obtain ⟨A, _, _, _, p, hbij⟩ := exists_points k G
  have := pointFunctor_full p hbij.surjective
  have := pointFunctor_essSurj p hbij
  have : (pointFunctor p).IsEquivalence := { }
  have (M : FDComod k A) : Module.Finite k ((pointFunctor p ⋙ F).obj M) :=
    inferInstanceAs (Module.Finite k (F.obj _))
  have h0 (M N) : μ (pointFunctor p) M N ≫ (pointFunctor p).map (FDComod.flip M N) =
      (β_ ((pointFunctor p).obj M) ((pointFunctor p).obj N)).hom ≫ μ (pointFunctor p) N M := by
    ext : 2
    exact TensorProduct.ext' fun a b => rfl
  obtain ⟨e, he⟩ := FDComod.exists_monoidal_iso_forgetModule (pointFunctor p ⋙ F)
    fun M N x y => by
      have h1 : μ (pointFunctor p ⋙ F) M N ≫ (pointFunctor p ⋙ F).map (FDComod.flip M N) =
          (β_ ((pointFunctor p ⋙ F).obj M) ((pointFunctor p ⋙ F).obj N)).hom ≫
            μ (pointFunctor p ⋙ F) N M := by
        rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Functor.comp_map,
          Category.assoc, ← F.map_comp, h0, F.map_comp, ← Category.assoc, hF, Category.assoc]
        rfl
      exact congr($h1 (x ⊗ₜ[k] y))
  have g : RetractPres.Generates (pointFunctor p).obj := fun Y =>
    let i := (pointFunctor p).objObjPreimageIso Y
    ⟨1, fun _ => (pointFunctor p).objPreimage Y, ⟨fun _ => i.inv, fun _ => i.hom, by simp⟩⟩
  obtain ⟨σ, hσ⟩ := g.exists_natIso (G := F) (G' := space k G) (fun M => e.app M) fun {M N} f => by
    obtain ⟨f, rfl⟩ := (pointFunctor p).map_surjective f
    exact e.hom.naturality f
  have h1 : Functor.whiskerLeft (pointFunctor p) σ.hom = e.hom :=
    NatTrans.ext (funext fun M => hσ M)
  refine ⟨σ, g.isMonoidal σ.hom ?_⟩
  rw [h1]
  exact ⟨he.unit, he.tensor⟩

/-- **Functors that respect signed flips** preserve the underlying spaces, with their parities. -/
theorem exists_monoidal_iso_space_of_superBraiding {H : Type u} [Group H] [Finite H] {u : G}
    {hu : u ∈ Subgroup.center G} {v : H} {hv : v ∈ Subgroup.center H} (hu2 : u * u = 1)
    (hv2 : v * v = 1) (F : FDRep k G ⥤ FDRep k H) [F.Monoidal] [F.Additive] [F.Linear k]
    (hF : ∀ X Y, μ F X Y ≫ F.map (FDRep.superBraiding u hu X Y) =
      FDRep.superBraiding v hv (F.obj X) (F.obj Y) ≫ μ F Y X) :
    (∀ X, F.map (FDRep.parity u hu X) = FDRep.parity v hv (F.obj X)) ∧
      ∃ e : F ⋙ space k H ≅ space k G, NatTrans.IsMonoidal e.hom := by
  have := fdRep_isFusion k G
  have := fdRep_isFusion k H
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := (FDRep k G))
  obtain ⟨_, _⟩ := HasSimpleBiproducts.exact F
  have := preservesFiniteLimits_ι k
  have := preservesFiniteColimits_ι k
  have hp (X : FDRep k G) : F.map (FDRep.parity u hu X) = FDRep.parity v hv (F.obj X) :=
    (map_parity hu2 hv2 F hF X).2 (by
      have h := FrobeniusPerron.FPdim_map_obj k k F X
      rw [FrobeniusPerron.FPdim_fdRep, FrobeniusPerron.FPdim_fdRep] at h
      exact_mod_cast h)
  have (X : FDRep k G) : Module.Finite k ((F ⋙ space k H).obj X) := (F.obj X).V.property
  have h1 (X Y : FDRep k G) : μ (F ⋙ space k H) X Y ≫ (F ⋙ space k H).map (β_ X Y).hom =
      (β_ ((F ⋙ space k H).obj X) ((F ⋙ space k H).obj Y)).hom ≫ μ (F ⋙ space k H) Y X :=
    congrArg (space k H).map (map_braiding_of_superBraiding hu2 F hF hp X Y)
  exact ⟨hp, exists_monoidal_iso_space (F ⋙ space k H) h1⟩

variable (k) in
/-- **The underlying spaces of super vector spaces** are finite-dimensional, the linear maps between
them that commute with the parities come from unique morphisms, and the super fibre functors of the
representations of finite groups preserve the underlying spaces and the parities. -/
theorem exists_superSpace : ∃ (W : (VecG.superVec k) ⥤ ModuleCat.{u} k) (_ : W.Monoidal), W.Faithful ∧
    (∀ X, Module.Finite k (W.obj X)) ∧
    (∀ {X Y : (VecG.superVec k)} (f : W.obj X ⟶ W.obj Y),
      W.map ((CatLib.TwoCategory.parity k).toIdInvolution.app X) ≫ f =
        f ≫ W.map ((CatLib.TwoCategory.parity k).toIdInvolution.app Y) → ∃ g, W.map g = f) ∧
    ∀ {G : Type u} [Group G] [Finite G] {u : G} {hu : u ∈ Subgroup.center G} (_ : u * u = 1)
      (F : FDRep k G ⥤ (VecG.superVec k)) [F.Monoidal] [F.Additive] [F.Linear k]
      (_ : ∀ X Y, μ F X Y ≫ F.map (FDRep.superBraiding u hu X Y) =
        (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X),
      (∀ X, F.map (FDRep.parity u hu X) = (CatLib.TwoCategory.parity k).toIdInvolution.app (F.obj X)) ∧
        ∃ κ : F ⋙ W ≅ space k G, NatTrans.IsMonoidal κ.hom := by
  let H := SuperVectorSpaces.ParityGroup.{u}
  let v : H := SuperVectorSpaces.generator
  have hv : v ∈ Subgroup.center H := Subgroup.mem_center_iff.mpr fun _ => mul_comm _ _
  have hv2 : v * v = 1 := SuperVectorSpaces.generator_sq
  have hH : ∀ h : H, h = 1 ∨ h = v := SuperVectorSpaces.eq_one_or_generator
  let e : VecG.superVec k ≌ FDRep k H := (VecG.sVecEquivalence k).equiv
  obtain ⟨hMon, _, he, hπ⟩ := superVec_equivalence k
  have : e.functor.Additive := (VecG.sVecEquivalence k).additive
  refine ⟨e.functor ⋙ space k H, inferInstance, inferInstance,
    fun X => (e.functor.obj X).V.property, fun {X Y} f hf => ?_,
    fun {G _ _ u hu} hu2 F _ _ _ hF => ?_⟩
  · let g : e.functor.obj X ⟶ e.functor.obj Y :=
      { hom := ObjectProperty.homMk f
        comm := fun h => ObjectProperty.hom_ext _ (by
          obtain rfl | rfl := hH h
          · rw [map_one, map_one]
            exact (Category.id_comp f).trans (Category.comp_id f).symm
          · have h1 (Z : (VecG.superVec k)) := congrArg (space k H).map (hπ Z)
            exact ((congrArg (· ≫ f) (h1 X)).symm.trans hf).trans (congrArg (f ≫ ·) (h1 Y))) }
    exact ⟨e.functor.preimage g, congrArg (space k H).map (e.functor.map_preimage g)⟩
  · have h1 (X Y) : μ (F ⋙ e.functor) X Y ≫ (F ⋙ e.functor).map (FDRep.superBraiding u hu X Y) =
        FDRep.superBraiding v hv ((F ⋙ e.functor).obj X) ((F ⋙ e.functor).obj Y) ≫
          μ (F ⋙ e.functor) Y X := by
      rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc,
        ← e.functor.map_comp, hF, e.functor.map_comp, ← Category.assoc, he, Category.assoc]
      rfl
    obtain ⟨h2, κ, hκ⟩ := exists_monoidal_iso_space_of_superBraiding hu2 hv2 (F ⋙ e.functor) h1
    exact ⟨fun X => e.functor.map_injective ((h2 X).trans (hπ _).symm), κ, hκ⟩

/-- A monoidal isomorphism of two functors followed by a faithful monoidal functor lifts to the two
functors if its components and their inverses lift. -/
theorem exists_monoidal_iso_of_whiskerRight {A B C : Type*} [Category* A] [MonoidalCategory A]
    [Category* B] [MonoidalCategory B] [Category* C] [MonoidalCategory C] {F F' : A ⥤ B}
    [F.Monoidal] [F'.Monoidal] (W : B ⥤ C) [W.Monoidal] [W.Faithful] (e : F ⋙ W ≅ F' ⋙ W)
    [he : NatTrans.IsMonoidal e.hom] (h : ∀ X, ∃ a, W.map a = e.hom.app X)
    (h' : ∀ X, ∃ b, W.map b = e.inv.app X) :
    ∃ i : F ≅ F', NatTrans.IsMonoidal i.hom ∧ ∀ X, W.map (i.hom.app X) = e.hom.app X := by
  choose a ha using h
  choose b hb using h'
  refine ⟨NatIso.ofComponents (fun X => ⟨a X, b X, W.map_injective ?_, W.map_injective ?_⟩)
    fun {X Y} f => W.map_injective ?_, ⟨W.map_injective ?_, fun X Y => W.map_injective ?_⟩, ha⟩
  · rw [W.map_comp, ha, hb, W.map_id]
    exact e.hom_inv_id_app X
  · rw [W.map_comp, ha, hb, W.map_id]
    exact e.inv_hom_id_app X
  · simp only [W.map_comp, ha]
    exact e.hom.naturality f
  · have h1 := he.unit
    rw [comp_ε, comp_ε, Category.assoc, cancel_epi] at h1
    rw [W.map_comp]
    exact (congrArg _ (ha _)).trans h1
  · have h1 := he.tensor X Y
    rw [comp_μ, comp_μ, Category.assoc, ← ha, ← ha, ← ha, μ_natural_assoc, cancel_epi] at h1
    rw [W.map_comp, W.map_comp]
    exact h1

/-- **Super fibre functors of the representations of a group** are isomorphic. -/
theorem exists_monoidal_iso_of_superBraiding {u : G} {hu : u ∈ Subgroup.center G}
    (hu2 : u * u = 1) (F F' : FDRep k G ⥤ (VecG.superVec k)) [F.Monoidal] [F.Additive] [F.Linear k]
    [F'.Monoidal] [F'.Additive] [F'.Linear k]
    (hF : ∀ X Y, μ F X Y ≫ F.map (FDRep.superBraiding u hu X Y) =
      (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X)
    (hF' : ∀ X Y, μ F' X Y ≫ F'.map (FDRep.superBraiding u hu X Y) =
      (β_ (F'.obj X) (F'.obj Y)).hom ≫ μ F' Y X) :
    ∃ e : F ≅ F', NatTrans.IsMonoidal e.hom := by
  obtain ⟨W, _, _, -, hfull, h⟩ := exists_superSpace k
  obtain ⟨hp, κ, hκ⟩ := h hu2 F hF
  obtain ⟨hp', κ', hκ'⟩ := h hu2 F' hF'
  have : NatTrans.IsMonoidal (κ ≪≫ κ'.symm).hom := by
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  obtain ⟨i, hi, -⟩ := exists_monoidal_iso_of_whiskerRight W (κ ≪≫ κ'.symm)
    (fun X => hfull _ (by
      rw [← hp, ← hp']
      exact (κ ≪≫ κ'.symm).hom.naturality _))
    fun X => hfull _ (by
      rw [← hp, ← hp']
      exact (κ ≪≫ κ'.symm).inv.naturality _)
  exact ⟨i, hi⟩

end CatLib.HigherCategory.EmergentFermions
