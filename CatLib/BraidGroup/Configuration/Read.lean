/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:27:49 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.Geometry

/-! # Recovering a braid from its geometric realization -/

@[expose] public section

open Function Equiv Filter Topology MulOpposite CatLib.Garside.Perm CatLib.ArtinBraid
open Path.Homotopic.Quotient renaming mk → pathClass
open scoped unitInterval

namespace CatLib.PlaneConfiguration

noncomputable section

variable {m : ℕ} {x y z : Unordered (m+1)} {p : Perm (Fin (m+1))}

lemma stretch_val (hp : Admits x.val p) {s : I} (hs : s ≠ 0) :
    seg x.val ((base (m+1)).val ∘ p) s = (stretch x hp s).val ∘ p := by
  let f := seg x.val ((base (m+1)).val ∘ p) s
  let y : Unordered (m+1) := {
    val := f ∘ ⇑p⁻¹
    property := by
      intro i j hij
      apply key_lt_iff.mpr
      exact Or.inl (stretch_strict hp hs (by simpa)) }
  have he : f = y.val ∘ p := by funext i; simp [y]
  have h : stretch x hp s = y := by
    rw [stretch_apply, project_eq (stretch_injective (unordered_injective x) hp s)]
    exact sort_eq_iff.mpr ⟨p,he⟩
  rw [h]; exact he

lemma stretch_change (hp : Admits x.val p) :
    ∀ᶠ s in 𝓝 (0 : I), s ≠ 0 → change x (stretch x hp s) = p := by
  let f : I → Ordered (m+1) := fun s =>
    ⟨seg x.val ((base (m+1)).val ∘ p) s, stretch_injective (unordered_injective x) hp s⟩
  have hc : Continuous f := (continuous_seg continuous_const continuous_const continuous_id).subtype_mk _
  have h0 : Refines x.val (f 0).val 1 := by simpa [f] using Refines.refl x.val
  filter_upwards [hc.continuousAt.eventually ((isOpen_refines _ _).mem_nhds h0)] with s hs
  intro he
  change Refines x.val (seg x.val ((base (m+1)).val ∘ p) s) 1 at hs
  rw [stretch_val hp he] at hs
  exact change_eq (show Refines x.val (stretch x hp s).val p from hs)

lemma stretch_stable (hp : Admits x.val p) {t : I} (ht : t ≠ 0) :
    ∀ᶠ s in 𝓝 t, change (stretch x hp t) (stretch x hp s) = 1 := by
  have hl : StrictMono fun i => ((stretch x hp t).val i).re := by
    intro i j hij
    have h := stretch_strict hp ht (i := p⁻¹ i) (j := p⁻¹ j) (by simpa)
    simpa [stretch_val hp ht] using h
  filter_upwards [(stretch x hp).continuous.continuousAt.eventually
    (eventually_change (stretch x hp t))] with s hs
  exact Equiv.ext (congrFun (show StrictMono (change (stretch x hp t) (stretch x hp s)) from
    fun i j hij => lt_of_re_lt (hs.1 i j (hl hij))).eq_id)

lemma transport_stretch (hp : Admits x.val p) :
    readStep_local.transport (pathClass (stretch x hp)) = liftPerm p⁻¹ := by
  let f : I → GroupOn (m+1) := fun t => if t = 0 then 1 else liftPerm p⁻¹
  have hf : ∀ t, ∀ᶠ s in 𝓝 t,
      f s = f t * readStep (stretch x hp t) (stretch x hp s) := by
    intro t
    rcases eq_or_ne t 0 with rfl|ht
    · filter_upwards [stretch_change hp] with s hs
      rcases eq_or_ne s 0 with rfl|he
      · simp [readStep_local.self]
      · simp [readStep, hs he, f, he]
    · filter_upwards [stretch_stable hp ht, isOpen_ne.mem_nhds ht] with s hs he
      simp [f,ht,he,readStep,hs,liftPerm,permBraid_one generatorRel]
  have h := congrArg IsLocalCocycle.Total.value (readStep_local.monodromy_mk _ f hf)
  simpa [f,IsLocalCocycle.transport] using h

def read (m : ℕ) : Loops (m+1) →* GroupOn (m+1) :=
  readStep_local.holonomyOp (base (m+1))

theorem read_geometric (p : Perm (Fin (m+1))) :
    read m (geometric p) = liftPerm p := by
  change readStep_local.transport ((pathClass (stretch (vertical (m+1)) (admits_one _))).symm.trans
    (pathClass (stretch (vertical (m+1)) (admits_vertical p⁻¹)))) = _
  simp [IsLocalCocycle.transport_trans,transport_stretch,liftPerm,permBraid_one generatorRel]

@[simp] theorem read_realize (b : GroupOn (m+1)) : read m (realize m b) = b := by
  have h : (read m).comp (realize m) = MonoidHom.id _ := by
    apply GroupOn.hom_ext
    intro i
    simp only [MonoidHom.comp_apply,realize_generator, read_geometric,liftPerm,
      permBraid_adjSwap generatorRel, MonoidHom.id_apply]
  exact DFunLike.congr_fun h b

end
end CatLib.PlaneConfiguration
