module

public import CatLib.FusionCategory.Frobenius.DeletionColors

/-! # Retractions onto colored three-strand groups -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Forget
open ArtinBraid BraidPadding ColoredBraid Disk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {I : Type*} {w : Fin 4 → I}




abbrev order (w : Fin 4 → I) (t : GroupOn 4) := w ∘ endpointPerm 4 t

theorem down {g : GroupOn 4} (t : GroupOn 4) (h : g ∈ stabilizer w) :
    t⁻¹*g*t ∈ stabilizer (order w t) := by
  change order w t ∘ endpointPerm 4 (t⁻¹*g*t) = order w t
  funext i
  simp only [order,Function.comp_apply,map_mul,map_inv,Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def,Equiv.apply_symm_apply]
  exact congrFun h _

theorem up {g : GroupOn 4} (t : GroupOn 4) (h : g ∈ stabilizer (order w t)) :
    t*g*t⁻¹ ∈ stabilizer w := by
  change w ∘ endpointPerm 4 (t*g*t⁻¹) = w
  funext i
  have e := congrFun h ((endpointPerm 4 t)⁻¹ i)
  simp only [order,Function.comp_apply,map_mul,map_inv,Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def,Equiv.apply_symm_apply] at e ⊢
  exact e

theorem orient {j : Sheet} (h : ∀ g : stabilizer w, act g.val j = j) :
    ∃ (t : GroupOn 4) (k : Sheet), act t k = j ∧ Ready (order w t) k := by
  cases j with
  | none =>
    obtain ⟨t,e⟩ := good_order w
    exact ⟨t,none,rfl,.inl rfl,fun _ => e,fun _ _ => rfl⟩
  | some i =>
    obtain ⟨t,e⟩ := endpointPerm_surjective 4 (Equiv.swap 3 i)
    have a : act t (some 3) = some i :=
      congrArg some (show endpointPerm 4 t 3 = i by rw [e,Equiv.swap_apply_left])
    refine ⟨t,some 3,a,.inr rfl,by simp,fun g hg => ?_⟩
    have b := h ⟨_,up t hg⟩
    change act (t*g*t⁻¹) (some i) = some i at b
    rw [← a,act_mul,act_mul,← act_mul t⁻¹,inv_mul_cancel,act_pure (map_one _)] at b
    exact (act t).injective b

structure Retraction (w : Fin 4 → I) (j : Sheet) where
  u : Fin 3 → I
  p : stabilizer w →* stabilizer u
  s : stabilizer u →* stabilizer w
  section_eq : ∀ g, p (s g) = g
  lift_disk : ∀ g : stabilizer u, DiskTwist g.val → DiskTwist (s g).val
  send_disk : ∀ g : stabilizer w, DiskTwist g.val →
    ∃ h : stabilizer u, DiskTwist h.val ∧ ∃ m : ℕ, p g = h^m
  square : ∀ g, p g = 1 → endpointPerm 4 g.val ^ 2 = 1
  kernel : ∀ g, p g = 1 → endpointPerm 4 g.val = 1 → cut g.val j = 1

theorem retract {j : Sheet} (h : ∀ g : stabilizer w, act g.val j = j) :
    Nonempty (Retraction w j) := by
  obtain ⟨t,k,a,r⟩ := orient h
  let u := colors (order w t)
  let p : stabilizer w →* stabilizer u := {
    toFun := fun g => ⟨_,(cut_color r (down t g.property)).1⟩
    map_one' := Subtype.ext (by
      change cut (t⁻¹ * 1 * t) k = 1
      rw [mul_one,inv_mul_cancel,cut_one])
    map_mul' := by
      intro x y
      apply Subtype.ext
      change cut (t⁻¹ * (x.val * y.val) * t) k =
        cut (t⁻¹*x.val*t) k * cut (t⁻¹*y.val*t) k
      rw [show t⁻¹ * (x.val * y.val) * t = (t⁻¹*x.val*t)*(t⁻¹*y.val*t) by group,
        cut_mul,r.stable _ (down t y.property)] }
  let s : stabilizer u →* stabilizer w :=
    (((MulAut.conj t).toMonoidHom.comp add).comp (stabilizer u).subtype).codRestrict _
      (fun g => up t (add_mem.mpr g.property))
  refine ⟨u,p,s,?_,?_,?_,?_,?_⟩
  · intro g
    apply Subtype.ext
    change cut (t⁻¹*(t*add g.val*t⁻¹)*t) k = g.val
    rw [show t⁻¹*(t*add g.val*t⁻¹)*t = add g.val by group,cut_add r.base]
  · exact fun g hg => (back_twist 1 hg).conjugate t
  · intro g hg
    have d : DiskTwist (t⁻¹*g.val*t) := by simpa only [inv_inv] using hg.conjugate t⁻¹
    obtain ⟨y,hy,m,e⟩ := cut_disk d k
    exact ⟨⟨y,pure_le_stabilizer u hy.pure⟩,hy,m,Subtype.ext e⟩
  · intro g hg
    have sq := (cut_color r (down t g.property)).2 (congrArg Subtype.val hg)
    rw [map_mul,map_mul,map_inv] at sq
    have b : endpointPerm 4 t⁻¹ * endpointPerm 4 g.val ^ 2 * (endpointPerm 4 t⁻¹)⁻¹ = 1 := by
      rw [← conj_pow,map_inv,inv_inv]; exact sq
    exact (MulAut.conj (endpointPerm 4 t⁻¹)).injective (b.trans (map_one _).symm)
  intro g hg pg
  have b : cut (t⁻¹*g.val*t) k = 1 := congrArg Subtype.val hg
  rw [cut_mul,cut_mul,act_pure pg,cut_inv,← act_mul,inv_mul_cancel,act_pure (map_one _),a] at b
  exact (MulAut.conj (cut t k)⁻¹).injective (by
    rw [map_one,MulAut.conj_apply,inv_inv]
    exact b)

end CatLib.Frobenius.External.Forget
