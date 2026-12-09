module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchProd
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfold
public import Mathlib.GroupTheory.DoubleCoset
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferIndex
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local fiber unfolding to Bruhat–Tits tree / split orbital integrals

Provides:
- `unfold_local_fiber_split`: expresses the weighted `L \ G₂ / K₂` sum as a constant times the
  Haar-weighted `T_loc \ G₂ / K_tree` orbital integral (matches `localGL2SplitOrbitalFn`),
- `unfold_local_fiber_elliptic`: in the elliptic case (`Finite (T_loc ⧸ H 1)`), expresses the
  weighted `L \ G₂ / K₂` sum as a constant times `∑' r : G₂ ⧸ K_tree, f₂ r.out` (matches
  `localGL2TreeOrbitalFn` and `localDivTreeOrbitalFn`).
-/

@[expose] public section
noncomputable section

open scoped Classical Pointwise

namespace Lib.HilbertGalois.SJL

private lemma mem_center_sup {G : Type*} [Group G] {Z K : Subgroup G}
    (hZ : Z ≤ Subgroup.center G) {x : G} :
    x ∈ Z ⊔ K ↔ ∃ z ∈ Z, ∃ k ∈ K, z * k = x := by
  let M : Subgroup G :=
    { carrier := {x | ∃ z ∈ Z, ∃ k ∈ K, z * k = x}
      one_mem' := ⟨1, Z.one_mem, 1, K.one_mem, one_mul 1⟩
      mul_mem' := by
        rintro _ _ ⟨z₁, hz₁, k₁, hk₁, rfl⟩ ⟨z₂, hz₂, k₂, hk₂, rfl⟩
        refine ⟨z₁ * z₂, Z.mul_mem hz₁ hz₂, k₁ * k₂, K.mul_mem hk₁ hk₂, ?_⟩
        have hc : k₁ * z₂ = z₂ * k₁ := Subgroup.mem_center_iff.mp (hZ hz₂) k₁
        calc (z₁ * z₂) * (k₁ * k₂) = z₁ * (z₂ * k₁) * k₂ := by group
          _ = z₁ * (k₁ * z₂) * k₂ := by rw [hc]
          _ = (z₁ * k₁) * (z₂ * k₂) := by group
      inv_mem' := by
        rintro _ ⟨z, hz, k, hk, rfl⟩
        refine ⟨z⁻¹, Z.inv_mem hz, k⁻¹, K.inv_mem hk, ?_⟩
        have hc : k⁻¹ * z⁻¹ = z⁻¹ * k⁻¹ := Subgroup.mem_center_iff.mp (hZ (Z.inv_mem hz)) k⁻¹
        rw [mul_inv_rev, hc] }
  have hM : Z ⊔ K = M := le_antisymm
    (sup_le (fun z hz ↦ ⟨z, hz, 1, K.one_mem, mul_one z⟩) (fun k hk ↦ ⟨1, Z.one_mem, k, hk, one_mul k⟩))
    (fun _ ⟨z, hz, k, hk, h⟩ ↦ h ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_left hz) (Subgroup.mem_sup_right hk))
  rw [hM]; rfl

private lemma H_eq_Z_sup_U {G : Type*} [Group G] {T_loc Z_loc K₂ : Subgroup G}
    (hZ_cent : Z_loc ≤ Subgroup.center G) (hZ_le : Z_loc ≤ T_loc) (g : G) :
    ((Z_loc ⊔ K₂).map (MulAut.conj g).toMonoidHom).comap T_loc.subtype =
      Z_loc.subgroupOf T_loc ⊔ (K₂.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype := by
  let U_g : Subgroup T_loc := (K₂.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro t ht
    obtain ⟨y, hy, hyg⟩ := ht
    obtain ⟨z, hz, k, hk, rfl⟩ := (mem_center_sup hZ_cent).mp hy
    have hz_comm : g * z * g⁻¹ = z := by
      rw [Subgroup.mem_center_iff.mp (hZ_cent hz) g]; group
    have hkg : g * k * g⁻¹ = z⁻¹ * t.1 := by
      have h1 : g * (z * k) * g⁻¹ = t.1 := hyg
      calc g * k * g⁻¹ = z⁻¹ * (g * z * g⁻¹) * (g * k * g⁻¹) := by rw [hz_comm]; group
        _ = z⁻¹ * (g * (z * k) * g⁻¹) := by group
        _ = z⁻¹ * t.1 := by rw [h1]
    have hzk : z⁻¹ * t.1 ∈ T_loc := T_loc.mul_mem (T_loc.inv_mem (hZ_le hz)) t.2
    have hu : (⟨z⁻¹ * t.1, hzk⟩ : T_loc) ∈ U_g := ⟨k, hk, by simpa [MulAut.conj_apply] using hkg⟩
    have hprod : (⟨z, hZ_le hz⟩ : T_loc) * ⟨z⁻¹ * t.1, hzk⟩ = t := Subtype.ext (by simp)
    rw [← hprod]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (S := Z_loc.subgroupOf T_loc) hz)
      (Subgroup.mem_sup_right (T := U_g) hu)
  · intro t ht
    refine ⟨t.1, Subgroup.mem_sup_left ht, ?_⟩
    change g * t.1 * g⁻¹ = t.1
    have hc : g * t.1 = t.1 * g := Subgroup.mem_center_iff.mp (hZ_cent ht) g
    rw [hc]; group
  · intro t ⟨k, hk, hkt⟩
    exact ⟨k, Subgroup.mem_sup_right hk, hkt⟩

private lemma Z_inf_U_eq {G : Type*} [Group G] {T_loc Z_loc K₂ : Subgroup G}
    (hZ_cent : Z_loc ≤ Subgroup.center G) (g : G) :
    Z_loc.subgroupOf T_loc ⊓ (K₂.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype =
      Z_loc.subgroupOf T_loc ⊓ (K₂.map (MulAut.conj (1 : G)).toMonoidHom).comap T_loc.subtype := by
  ext t; simp only [Subgroup.mem_inf, Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, one_mul, inv_one, mul_one]
  refine and_congr_right fun ht ↦ ⟨fun ⟨k, hk, hkt⟩ ↦ ?_, fun ⟨k, hk, hkt⟩ ↦ ?_⟩
  · have ht_c : g⁻¹ * t.1 * g = t.1 := by
      rw [Subgroup.mem_center_iff.mp (hZ_cent ht) g⁻¹]; group
    refine ⟨t.1, ?_, rfl⟩
    have hkt' : g * k * g⁻¹ = t.1 := hkt
    have hkeq : k = t.1 := by rw [← ht_c, ← hkt']; group
    rwa [← hkeq]
  · refine ⟨t.1, ?_, ?_⟩
    · change k = t.1 at hkt; rwa [← hkt]
    · change g * t.1 * g⁻¹ = t.1
      rw [Subgroup.mem_center_iff.mp (hZ_cent ht) g]; group

private lemma local_fiber_equiv {G₂ : Type*} [Group G₂] (T_loc : Subgroup G₂)
    (hT_comm : ∀ a b : T_loc, a * b = b * a)
    (Z_loc K₂ : Subgroup G₂) (hZ_cent : Z_loc ≤ Subgroup.center G₂) (hZ_le : Z_loc ≤ T_loc)
    (L : Subgroup T_loc) (q : DoubleCoset.Quotient (T_loc : Set G₂) ((Z_loc ⊔ K₂ : Subgroup G₂) : Set G₂)) :
    let π : Quotient (sjlDoubleCoset T_loc.subtype K₂ L) →
        DoubleCoset.Quotient (T_loc : Set G₂) ((Z_loc ⊔ K₂ : Subgroup G₂) : Set G₂) :=
      fun p ↦ Quotient.liftOn' p (fun g ↦ DoubleCoset.mk T_loc (Z_loc ⊔ K₂) g) fun _ _ ⟨l, k, h⟩ ↦
        DoubleCoset.eq.mpr ⟨l.1.1, l.1.2, k.1, Subgroup.mem_sup_right k.2, h⟩
    let U_q : Subgroup T_loc := (K₂.map (MulAut.conj q.out).toMonoidHom).comap T_loc.subtype
    Nonempty ((T_loc ⧸ (L ⊔ U_q)) ≃ {p : Quotient (sjlDoubleCoset T_loc.subtype K₂ L) // π p = q}) := by
  intro π U_q
  let _ : CommGroup T_loc := { (inferInstance : Group T_loc) with mul_comm := hT_comm }
  let K_tree := Z_loc ⊔ K₂
  have hπ_mk (g : G₂) : π (Quotient.mk (sjlDoubleCoset T_loc.subtype K₂ L) g) = DoubleCoset.mk T_loc K_tree g := rfl
  let toF (c : T_loc ⧸ (L ⊔ U_q)) : {p : Quotient (sjlDoubleCoset T_loc.subtype K₂ L) // π p = q} :=
    Quotient.liftOn' c
      (fun t ↦ ⟨Quotient.mk (sjlDoubleCoset T_loc.subtype K₂ L) (t.1 * q.out), by
        rw [hπ_mk]
        exact (DoubleCoset.eq.mpr ⟨t.1, t.2, 1, K_tree.one_mem, by simp⟩).symm.trans (DoubleCoset.out_eq' q)⟩)
      fun t₁ t₂ ht ↦ Subtype.ext <| by
        have hmem : t₁⁻¹ * t₂ ∈ L ⊔ U_q := QuotientGroup.leftRel_apply.mp ht
        obtain ⟨l, hl, u, hu, hlu⟩ := Subgroup.mem_sup.mp hmem
        obtain ⟨k, hk, hku⟩ := hu
        have hku' : q.out * k * q.out⁻¹ = u.1 := hku
        refine Quotient.sound (s := sjlDoubleCoset T_loc.subtype K₂ L) ⟨⟨l, hl⟩, ⟨k, hk⟩, ?_⟩
        have h1 : t₂.1 = t₁.1 * (l.1 * u.1) := by
          have := congrArg (fun x : T_loc ↦ (t₁ * x).1) hlu
          simpa using this.symm
        calc t₂.1 * q.out = (t₁.1 * (l.1 * u.1)) * q.out := by rw [h1]
          _ = (l.1 * t₁.1) * (u.1 * q.out) := by
            have hc : t₁.1 * l.1 = l.1 * t₁.1 := congrArg Subtype.val (hT_comm t₁ l)
            calc t₁.1 * (l.1 * u.1) * q.out = (t₁.1 * l.1) * (u.1 * q.out) := by group
              _ = (l.1 * t₁.1) * (u.1 * q.out) := by rw [hc]
          _ = l.1 * (t₁.1 * q.out) * k := by rw [← hku']; group
  refine ⟨Equiv.ofBijective toF ⟨fun c₁ c₂ h ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩⟩
  · induction c₁ using Quotient.inductionOn' with | h t₁ =>
    induction c₂ using Quotient.inductionOn' with | h t₂ =>
    obtain ⟨l, k, hlk⟩ := Quotient.exact (congrArg Subtype.val h)
    have hlk' : t₂.1 * q.out = l.1.1 * (t₁.1 * q.out) * k.1 := hlk
    apply QuotientGroup.eq.mpr
    have hu : (l.1⁻¹ * (t₁⁻¹ * t₂)).1 = q.out * k.1 * q.out⁻¹ := by
      have hc : l.1.1 * t₁.1 = t₁.1 * l.1.1 := congrArg Subtype.val (hT_comm l.1 t₁)
      calc (l.1⁻¹ * (t₁⁻¹ * t₂)).1 = l.1.1⁻¹ * (t₁.1⁻¹ * t₂.1) := rfl
        _ = (t₁.1 * l.1.1)⁻¹ * t₂.1 := by group
        _ = (l.1.1 * t₁.1)⁻¹ * t₂.1 := by rw [hc]
        _ = (l.1.1 * t₁.1)⁻¹ * (t₂.1 * q.out) * q.out⁻¹ := by group
        _ = (l.1.1 * t₁.1)⁻¹ * (l.1.1 * (t₁.1 * q.out) * k.1) * q.out⁻¹ := by rw [hlk']
        _ = q.out * k.1 * q.out⁻¹ := by group
    have hu_mem : l.1⁻¹ * (t₁⁻¹ * t₂) ∈ U_q := ⟨k.1, k.2, hu.symm⟩
    rw [show t₁⁻¹ * t₂ = l.1 * (l.1⁻¹ * (t₁⁻¹ * t₂)) by group]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left l.2) (Subgroup.mem_sup_right hu_mem)
  · have hmk : DoubleCoset.mk T_loc K_tree q.out = DoubleCoset.mk T_loc K_tree p.out := by
      have h1 : π (Quotient.mk (sjlDoubleCoset T_loc.subtype K₂ L) p.out) = q := by
        rw [Quotient.out_eq p]; exact hp
      rw [DoubleCoset.out_eq' q]; exact h1.symm
    obtain ⟨t, ht, y, hy, hty⟩ := DoubleCoset.eq.mp hmk
    obtain ⟨z, hz, k, hk, rfl⟩ := (mem_center_sup hZ_cent).mp hy
    refine ⟨QuotientGroup.mk (⟨t, ht⟩ * ⟨z, hZ_le hz⟩), Subtype.ext ?_⟩
    change Quotient.mk (sjlDoubleCoset T_loc.subtype K₂ L) ((t * z) * q.out) = p
    refine (Quotient.sound (s := sjlDoubleCoset T_loc.subtype K₂ L) ⟨1, ⟨k, hk⟩, ?_⟩).trans (Quotient.out_eq p)
    have hz_c : q.out * z = z * q.out := Subgroup.mem_center_iff.mp (hZ_cent hz) q.out
    calc p.out = t * q.out * (z * k) := hty
      _ = t * (q.out * z) * k := by group
      _ = t * (z * q.out) * k := by rw [hz_c]
      _ = 1 * ((t * z) * q.out) * k := by group

/-- Local fiber unfolding for the split/general Haar-weighted orbital integral. -/
theorem unfold_local_fiber_split {G₂ : Type*} [Group G₂] (T_loc : Subgroup G₂)
    (hT_comm : ∀ a b : T_loc, a * b = b * a)
    (Z_loc K₂ : Subgroup G₂) (hZ_cent : Z_loc ≤ Subgroup.center G₂) (hZ_le : Z_loc ≤ T_loc)
    (L Z : Subgroup T_loc) (hZL : Z ≤ L)
    (hZ_K₂ : ∀ g : G₂, Z ≤ (K₂.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype)
    (hfin_LU : ∀ g : G₂, Finite (T_loc ⧸ (L ⊔ (K₂.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype)))
    (hfin_LZ : ∀ g : G₂, Finite ((L ⊓ (K₂.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype : Subgroup T_loc) ⧸
      Z.subgroupOf _))
    (hfin_U1 : ∀ g : G₂, Finite (((K₂.map (MulAut.conj (1 : G₂)).toMonoidHom).comap T_loc.subtype) ⧸
      (((K₂.map (MulAut.conj (1 : G₂)).toMonoidHom).comap T_loc.subtype) ⊓
        ((K₂.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype)).subgroupOf _))
    (hfin_U2 : ∀ g : G₂, Finite (((K₂.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype) ⧸
      (((K₂.map (MulAut.conj (1 : G₂)).toMonoidHom).comap T_loc.subtype) ⊓
        ((K₂.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype)).subgroupOf _))
    (f₂ : G₂ → ℂ)
    (hf_T : ∀ t ∈ T_loc, ∀ g, f₂ (t * g) = f₂ g)
    (hf_K : ∀ u ∈ Z_loc ⊔ K₂, ∀ g, f₂ (g * u) = f₂ g)
    (hsupp : Set.Finite {p : Quotient (sjlDoubleCoset T_loc.subtype K₂ L) | f₂ p.out ≠ 0}) :
    let K_tree : Subgroup G₂ := Z_loc ⊔ K₂
    let U₁ : Subgroup T_loc := (K₂.map (MulAut.conj (1 : G₂)).toMonoidHom).comap T_loc.subtype
    let H₀ : Subgroup G₂ := T_loc ⊓ K_tree
    ∑' p : Quotient (sjlDoubleCoset T_loc.subtype K₂ L),
        ((Nat.card (sjlStab T_loc.subtype K₂ L p.out ⧸ Z.subgroupOf (sjlStab T_loc.subtype K₂ L p.out)) : ℂ)⁻¹) *
          f₂ p.out =
      ((Nat.card (T_loc ⧸ (L ⊔ U₁)) : ℂ) /
        (Nat.card ((L ⊓ U₁ : Subgroup T_loc) ⧸ Z.subgroupOf (L ⊓ U₁)) : ℂ)) *
        ∑' q : DoubleCoset.Quotient (T_loc : Set G₂) (K_tree : Set G₂),
          let H_g : Subgroup G₂ := T_loc ⊓ K_tree.map (MulAut.conj q.out).toMonoidHom
          ((Nat.card (H₀ ⧸ (H₀ ⊓ H_g).subgroupOf H₀) : ℂ) /
            (Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) : ℂ)) * f₂ q.out := by
  intro K_tree U₁ H₀
  let _ : CommGroup T_loc := { (inferInstance : Group T_loc) with mul_comm := hT_comm }
  let U (g : G₂) : Subgroup T_loc := (K₂.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype
  let H (g : G₂) : Subgroup T_loc := (K_tree.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype
  let π : Quotient (sjlDoubleCoset T_loc.subtype K₂ L) →
      DoubleCoset.Quotient (T_loc : Set G₂) (K_tree : Set G₂) :=
    fun p ↦ Quotient.liftOn' p (fun g ↦ DoubleCoset.mk T_loc K_tree g) fun g₁ g₂ ⟨l, k, h⟩ ↦
      DoubleCoset.eq.mpr ⟨l.1.1, l.1.2, k.1, Subgroup.mem_sup_right k.2, h⟩
  have hf_π (p : Quotient (sjlDoubleCoset T_loc.subtype K₂ L)) : f₂ p.out = f₂ (π p).out := by
    have hmk : DoubleCoset.mk T_loc K_tree (π p).out = DoubleCoset.mk T_loc K_tree p.out :=
      (DoubleCoset.out_eq' (π p)).trans (congrArg π (Quotient.out_eq p)).symm
    obtain ⟨t, ht, u, hu, htu⟩ := DoubleCoset.eq.mp hmk
    rw [htu, hf_K u hu, hf_T t ht]
  have hstab_π (p : Quotient (sjlDoubleCoset T_loc.subtype K₂ L)) :
      sjlStab T_loc.subtype K₂ L p.out = L ⊓ U (π p).out := by
    have hmk : DoubleCoset.mk T_loc K_tree (π p).out = DoubleCoset.mk T_loc K_tree p.out :=
      (DoubleCoset.out_eq' (π p)).trans (congrArg π (Quotient.out_eq p)).symm
    obtain ⟨t, ht, y, hy, hty⟩ := DoubleCoset.eq.mp hmk
    obtain ⟨z, hz, k, hk, rfl⟩ := (mem_center_sup hZ_cent).mp hy
    ext s; simp only [mem_sjlStab_iff, Subgroup.mem_inf, U, Subgroup.mem_comap, Subgroup.mem_map,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine and_congr Iff.rfl ⟨fun hs ↦ ⟨_, K₂.mul_mem (K₂.mul_mem hk hs) (K₂.inv_mem hk), ?_⟩,
      fun ⟨k', hk', hks⟩ ↦ ?_⟩
    · have hz_c : s.1 * z = z * s.1 := Subgroup.mem_center_iff.mp (hZ_cent hz) s.1
      have ht_c : t * s.1 = s.1 * t := congrArg Subtype.val (hT_comm ⟨t, ht⟩ s)
      rw [hty]
      have hzm : (π p).out * z = z * (π p).out := Subgroup.mem_center_iff.mp (hZ_cent hz) (π p).out
      have hzi : (π p).out⁻¹ * z⁻¹ = z⁻¹ * (π p).out⁻¹ := by
        calc (π p).out⁻¹ * z⁻¹ = (z * (π p).out)⁻¹ := by group
          _ = ((π p).out * z)⁻¹ := by rw [← hzm]
          _ = z⁻¹ * (π p).out⁻¹ := by group
      change (π p).out * (k * ((t * (π p).out * (z * k))⁻¹ * s.1 * (t * (π p).out * (z * k))) * k⁻¹) * (π p).out⁻¹ = s.1
      calc (π p).out * (k * ((t * (π p).out * (z * k))⁻¹ * s.1 * (t * (π p).out * (z * k))) * k⁻¹) * (π p).out⁻¹
          = (π p).out * (z⁻¹ * (π p).out⁻¹) * (t⁻¹ * s.1 * t) * ((π p).out * z) * (π p).out⁻¹ := by group
        _ = (π p).out * ((π p).out⁻¹ * z⁻¹) * (t⁻¹ * s.1 * t) * (z * (π p).out) * (π p).out⁻¹ := by rw [← hzi, hzm]
        _ = z⁻¹ * (t⁻¹ * s.1 * t) * z := by group
        _ = z⁻¹ * s.1 * z := by rw [show t⁻¹ * s.1 * t = s.1 by rw [mul_assoc, ← ht_c]; group]
        _ = s.1 := by rw [mul_assoc, hz_c]; group
    · have hz_c : s.1 * z = z * s.1 := Subgroup.mem_center_iff.mp (hZ_cent hz) s.1
      have ht_c : t * s.1 = s.1 * t := congrArg Subtype.val (hT_comm ⟨t, ht⟩ s)
      have hks' : (π p).out * k' * (π p).out⁻¹ = s.1 := hks
      have hzm : (π p).out * z = z * (π p).out := Subgroup.mem_center_iff.mp (hZ_cent hz) (π p).out
      have hzmi : z⁻¹ * (π p).out⁻¹ = (π p).out⁻¹ * z⁻¹ := by
        calc z⁻¹ * (π p).out⁻¹ = ((π p).out * z)⁻¹ := by group
          _ = (z * (π p).out)⁻¹ := by rw [hzm]
          _ = (π p).out⁻¹ * z⁻¹ := by group
      change (p.out)⁻¹ * s.1 * p.out ∈ K₂
      rw [hty, show (t * (π p).out * (z * k))⁻¹ * s.1 * (t * (π p).out * (z * k)) = k⁻¹ * k' * k by
        calc (t * (π p).out * (z * k))⁻¹ * s.1 * (t * (π p).out * (z * k))
            = k⁻¹ * (z⁻¹ * (π p).out⁻¹) * (t⁻¹ * s.1 * t) * ((π p).out * z) * k := by group
          _ = k⁻¹ * ((π p).out⁻¹ * z⁻¹) * (t⁻¹ * s.1 * t) * (z * (π p).out) * k := by rw [hzmi, hzm]
          _ = k⁻¹ * (π p).out⁻¹ * (z⁻¹ * (t⁻¹ * s.1 * t) * z) * (π p).out * k := by group
          _ = k⁻¹ * ((π p).out⁻¹ * s.1 * (π p).out) * k := by
              rw [show t⁻¹ * s.1 * t = s.1 by rw [mul_assoc, ← ht_c]; group,
                  show z⁻¹ * s.1 * z = s.1 by rw [mul_assoc, hz_c]; group]; group
          _ = k⁻¹ * k' * k := by rw [← hks']; group]
      exact K₂.mul_mem (K₂.mul_mem (K₂.inv_mem hk) hk') hk
  have hH_card_eq (g : G₂) :
      let H_g : Subgroup G₂ := T_loc ⊓ K_tree.map (MulAut.conj g).toMonoidHom
      Nat.card (H 1 ⧸ (H 1 ⊓ H g).subgroupOf (H 1)) = Nat.card (H₀ ⧸ (H₀ ⊓ H_g).subgroupOf H₀) ∧
      Nat.card (H g ⧸ (H 1 ⊓ H g).subgroupOf (H g)) = Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) := by
    intro H_g
    have heq0 : ∀ x : T_loc, x ∈ H 1 ↔ x.1 ∈ H₀ := fun x ↦ by
      simp only [H, H₀, Subgroup.mem_comap, Subgroup.mem_map, Subgroup.coe_subtype, Subgroup.mem_inf,
        MulEquiv.coe_toMonoidHom, MulAut.conj_apply, one_mul, inv_one, mul_one, exists_eq_right, x.2, true_and]
    have heqg : ∀ x : T_loc, x ∈ H g ↔ x.1 ∈ H_g := fun x ↦ by
      simp only [H, H_g, Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.mem_inf, x.2, true_and]
    let e0 : H 1 ≃* H₀ := ⟨⟨fun x ↦ ⟨x.1.1, (heq0 x.1).mp x.2⟩,
      fun y ↦ ⟨⟨y.1, y.2.1⟩, (heq0 ⟨y.1, y.2.1⟩).mpr y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let eg : H g ≃* H_g := ⟨⟨fun x ↦ ⟨x.1.1, (heqg x.1).mp x.2⟩,
      fun y ↦ ⟨⟨y.1, y.2.1⟩, (heqg ⟨y.1, y.2.1⟩).mpr y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    refine ⟨Nat.card_congr (Quotient.congr e0.toEquiv fun a b ↦ ?_),
      Nat.card_congr (Quotient.congr eg.toEquiv fun a b ↦ ?_)⟩
    · simp only [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
      change (a⁻¹ * b).1 ∈ H 1 ∧ (a⁻¹ * b).1 ∈ H g ↔ (e0 a⁻¹ * e0 b).1 ∈ H₀ ∧ (e0 a⁻¹ * e0 b).1 ∈ H_g
      rw [← map_mul, heq0, heqg]
      exact ⟨fun h ↦ h, fun h ↦ h⟩
    · simp only [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
      change (a⁻¹ * b).1 ∈ H 1 ∧ (a⁻¹ * b).1 ∈ H g ↔ (eg a⁻¹ * eg b).1 ∈ H₀ ∧ (eg a⁻¹ * eg b).1 ∈ H_g
      rw [← map_mul, heq0, heqg]
      exact ⟨fun h ↦ h, fun h ↦ h⟩
  let S_q : Finset (DoubleCoset.Quotient (T_loc : Set G₂) (K_tree : Set G₂)) := hsupp.toFinset.image π
  have hzero_q (q : DoubleCoset.Quotient (T_loc : Set G₂) (K_tree : Set G₂)) (hq : q ∉ S_q) : f₂ q.out = 0 := by
    by_contra hne; apply hq
    let p := Quotient.mk (sjlDoubleCoset T_loc.subtype K₂ L) q.out
    have hπp : π p = q := DoubleCoset.out_eq' q
    exact Finset.mem_image.mpr ⟨p, hsupp.mem_toFinset.mpr (by
      change f₂ p.out ≠ 0; rwa [hf_π, hπp]), hπp⟩
  rw [tsum_eq_sum (s := hsupp.toFinset) fun p hp ↦ by
      rw [show f₂ p.out = 0 by by_contra h0; exact hp (hsupp.mem_toFinset.mpr h0), mul_zero],
    tsum_eq_sum (s := S_q) fun q hq ↦ by rw [hzero_q q hq, mul_zero],
    ← Finset.sum_fiberwise_of_maps_to (s := hsupp.toFinset) (t := S_q) (g := π)
      (fun p hp ↦ Finset.mem_image_of_mem π hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  obtain ⟨eF⟩ := local_fiber_equiv T_loc hT_comm Z_loc K₂ hZ_cent hZ_le L q
  have _ : Finite (T_loc ⧸ (L ⊔ U q.out)) := hfin_LU q.out
  have _ : Finite (T_loc ⧸ (L ⊔ U₁)) := hfin_LU 1
  have _ : Finite ((L ⊓ U q.out : Subgroup T_loc) ⧸ Z.subgroupOf _) := hfin_LZ q.out
  have _ : Finite ((L ⊓ U₁ : Subgroup T_loc) ⧸ Z.subgroupOf _) := hfin_LZ 1
  have _ : Finite (U₁ ⧸ (U₁ ⊓ U q.out).subgroupOf U₁) := hfin_U1 q.out
  have _ : Finite (U q.out ⧸ (U₁ ⊓ U q.out).subgroupOf (U q.out)) := hfin_U2 q.out
  have _ : Finite {p : Quotient (sjlDoubleCoset T_loc.subtype K₂ L) // π p = q} := Finite.of_equiv _ eF
  let _ := Fintype.ofFinite {p : Quotient (sjlDoubleCoset T_loc.subtype K₂ L) // π p = q}
  let _ := Fintype.ofFinite (T_loc ⧸ (L ⊔ U q.out))
  by_cases hfq : f₂ q.out = 0
  · rw [hfq, mul_zero, mul_zero]
    exact Finset.sum_eq_zero fun p hp ↦ by rw [hf_π, (Finset.mem_filter.mp hp).2, hfq, mul_zero]
  · have hflt : (hsupp.toFinset.filter fun p ↦ π p = q).card = Nat.card (T_loc ⧸ (L ⊔ U q.out)) := by
      let eSub : ↥(hsupp.toFinset.filter fun p ↦ π p = q) ≃
          {p : Quotient (sjlDoubleCoset T_loc.subtype K₂ L) // π p = q} :=
        ⟨fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩,
         fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨hsupp.mem_toFinset.mpr (by
           change f₂ p.1.out ≠ 0; rw [hf_π, p.2]; exact hfq), p.2⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Fintype.card_coe, Fintype.card_congr (eSub.trans eF.symm), Nat.card_eq_fintype_card]
    have hsum_f : ∑ p ∈ hsupp.toFinset with π p = q,
          ((Nat.card (sjlStab T_loc.subtype K₂ L p.out ⧸ Z.subgroupOf _) : ℂ)⁻¹) * f₂ p.out =
        (Nat.card (T_loc ⧸ (L ⊔ U q.out)) : ℂ) *
          ((Nat.card ((L ⊓ U q.out : Subgroup T_loc) ⧸ Z.subgroupOf _) : ℂ)⁻¹ * f₂ q.out) := by
      rw [← hflt, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun p hp ↦ by
        rw [hf_π, hstab_π, (Finset.mem_filter.mp hp).2]
    rw [hsum_f]
    have h_ab := abelian_quot_index_ratio L U₁ (U q.out) Z (fun z hz ↦ ⟨⟨hZL hz, hZ_K₂ 1 hz⟩, hZ_K₂ q.out hz⟩)
    have h_tr := tree_centralizer_index_ratio (Z_loc.subgroupOf T_loc) U₁ (U q.out) (Z_inf_U_eq hZ_cent q.out).symm
    have hH1 : Z_loc.subgroupOf T_loc ⊔ U₁ = H 1 := (H_eq_Z_sup_U hZ_cent hZ_le 1).symm
    have hHg : Z_loc.subgroupOf T_loc ⊔ U q.out = H q.out := (H_eq_Z_sup_U hZ_cent hZ_le q.out).symm
    dsimp only at h_tr
    rw [hH1, hHg] at h_tr
    obtain ⟨hc1, hcg⟩ := hH_card_eq q.out
    rw [hc1, hcg] at h_tr
    let H_g : Subgroup G₂ := T_loc ⊓ K_tree.map (MulAut.conj q.out).toMonoidHom
    have h_abC : (Nat.card (T_loc ⧸ (L ⊔ U₁)) : ℂ) * (Nat.card (U₁ ⧸ (U₁ ⊓ U q.out).subgroupOf U₁) : ℂ) *
        (Nat.card ((L ⊓ U q.out : Subgroup T_loc) ⧸ Z.subgroupOf _) : ℂ) =
        (Nat.card (T_loc ⧸ (L ⊔ U q.out)) : ℂ) * (Nat.card (U q.out ⧸ (U₁ ⊓ U q.out).subgroupOf (U q.out)) : ℂ) *
        (Nat.card ((L ⊓ U₁ : Subgroup T_loc) ⧸ Z.subgroupOf _) : ℂ) := by exact_mod_cast h_ab
    have h_trC : (Nat.card (H₀ ⧸ (H₀ ⊓ H_g).subgroupOf H₀) : ℂ) *
        (Nat.card (U q.out ⧸ (U₁ ⊓ U q.out).subgroupOf (U q.out)) : ℂ) =
        (Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) : ℂ) *
        (Nat.card (U₁ ⧸ (U₁ ⊓ U q.out).subgroupOf U₁) : ℂ) := by exact_mod_cast h_tr
    have hfin_Hg : Finite (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) := by
      have hpos : 0 < Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) := by
        by_contra h0; push Not at h0
        have hzero : Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) = 0 := Nat.le_zero.mp h0
        rw [hzero, zero_mul] at h_tr
        have hposU : 0 < Nat.card (U q.out ⧸ (U₁ ⊓ U q.out).subgroupOf (U q.out)) := Nat.card_pos
        have hfin_H1 : Finite (H 1 ⧸ (H 1 ⊓ H q.out).subgroupOf (H 1)) := by
          let π1 : U₁ →* H 1 ⧸ (H 1 ⊓ H q.out).subgroupOf (H 1) :=
            (QuotientGroup.mk' _).comp (Subgroup.inclusion (hH1 ▸ le_sup_right))
          have hsurj : Function.Surjective π1 := fun c ↦ by
            induction c using Quotient.inductionOn' with | h x =>
            have hx' : x.1 ∈ Z_loc.subgroupOf T_loc ⊔ U₁ := by rw [hH1]; exact x.2
            obtain ⟨z, hz, u, hu, hzu⟩ := Subgroup.mem_sup.mp hx'
            refine ⟨⟨u, hu⟩, QuotientGroup.eq.mpr ?_⟩
            change u⁻¹ * x.1 ∈ H 1 ⊓ H q.out
            rw [show u⁻¹ * x.1 = z by rw [← hzu, hT_comm z u, inv_mul_cancel_left]]
            exact ⟨by rw [← hH1]; exact Subgroup.mem_sup_left hz, by rw [← hHg]; exact Subgroup.mem_sup_left hz⟩
          have hker : (U₁ ⊓ U q.out).subgroupOf U₁ ≤ π1.ker := fun u hu ↦ by
            change (QuotientGroup.mk (Subgroup.inclusion (hH1 ▸ le_sup_right) u) :
              H 1 ⧸ (H 1 ⊓ H q.out).subgroupOf (H 1)) = 1
            rw [QuotientGroup.eq_one_iff]
            exact ⟨by change u.1 ∈ H 1; rw [← hH1]; exact Subgroup.mem_sup_right hu.1,
              by change u.1 ∈ H q.out; rw [← hHg]; exact Subgroup.mem_sup_right hu.2⟩
          exact Finite.of_surjective (QuotientGroup.lift _ π1 hker) fun c ↦
            let ⟨u, hu⟩ := hsurj c; ⟨QuotientGroup.mk u, hu⟩
        have hposH1 : 0 < Nat.card (H₀ ⧸ (H₀ ⊓ H_g).subgroupOf H₀) := by
          rw [← hc1]; exact Nat.card_pos
        exact (mul_pos hposH1 hposU).ne' h_tr
      exact Nat.finite_of_card_ne_zero hpos.ne'
    have hn1 : (Nat.card ((L ⊓ U q.out : Subgroup T_loc) ⧸ Z.subgroupOf _) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hn2 : (Nat.card ((L ⊓ U₁ : Subgroup T_loc) ⧸ Z.subgroupOf _) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hn3 : (Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hn4 : (Nat.card (U₁ ⧸ (U₁ ⊓ U q.out).subgroupOf U₁) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hn5 : (Nat.card (U q.out ⧸ (U₁ ⊓ U q.out).subgroupOf (U q.out)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    dsimp only
    rw [← mul_assoc _ _ (f₂ q.out), ← mul_assoc _ _ (f₂ q.out)]
    congr 1
    change (Nat.card (T_loc ⧸ (L ⊔ U q.out)) : ℂ) * (Nat.card ((L ⊓ U q.out : Subgroup T_loc) ⧸ Z.subgroupOf _) : ℂ)⁻¹ =
      (Nat.card (T_loc ⧸ (L ⊔ U₁)) : ℂ) / (Nat.card ((L ⊓ U₁ : Subgroup T_loc) ⧸ Z.subgroupOf _) : ℂ) *
      ((Nat.card (H₀ ⧸ (H₀ ⊓ H_g).subgroupOf H₀) : ℂ) / (Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) : ℂ))
    have hmul : (Nat.card (T_loc ⧸ (L ⊔ U q.out)) : ℂ) * (Nat.card ((L ⊓ U₁ : Subgroup T_loc) ⧸ Z.subgroupOf _) : ℂ) *
        (Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) : ℂ) =
        (Nat.card (T_loc ⧸ (L ⊔ U₁)) : ℂ) * (Nat.card (H₀ ⧸ (H₀ ⊓ H_g).subgroupOf H₀) : ℂ) *
        (Nat.card ((L ⊓ U q.out : Subgroup T_loc) ⧸ Z.subgroupOf _) : ℂ) :=
      mul_right_cancel₀ (mul_ne_zero hn4 hn5) <| by
        calc (Nat.card (T_loc ⧸ (L ⊔ U q.out)) : ℂ) * (Nat.card ((L ⊓ U₁ : Subgroup T_loc) ⧸ Z.subgroupOf _) : ℂ) *
              (Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) : ℂ) *
              ((Nat.card (U₁ ⧸ (U₁ ⊓ U q.out).subgroupOf U₁) : ℂ) *
               (Nat.card (U q.out ⧸ (U₁ ⊓ U q.out).subgroupOf (U q.out)) : ℂ))
            = ((Nat.card (T_loc ⧸ (L ⊔ U q.out)) : ℂ) * (Nat.card (U q.out ⧸ (U₁ ⊓ U q.out).subgroupOf (U q.out)) : ℂ) *
                (Nat.card ((L ⊓ U₁ : Subgroup T_loc) ⧸ Z.subgroupOf _) : ℂ)) *
              ((Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) : ℂ) *
                (Nat.card (U₁ ⧸ (U₁ ⊓ U q.out).subgroupOf U₁) : ℂ)) := by ring
          _ = ((Nat.card (T_loc ⧸ (L ⊔ U₁)) : ℂ) * (Nat.card (U₁ ⧸ (U₁ ⊓ U q.out).subgroupOf U₁) : ℂ) *
                (Nat.card ((L ⊓ U q.out : Subgroup T_loc) ⧸ Z.subgroupOf _) : ℂ)) *
              ((Nat.card (H₀ ⧸ (H₀ ⊓ H_g).subgroupOf H₀) : ℂ) *
                (Nat.card (U q.out ⧸ (U₁ ⊓ U q.out).subgroupOf (U q.out)) : ℂ)) := by rw [← h_abC, ← h_trC]
          _ = (Nat.card (T_loc ⧸ (L ⊔ U₁)) : ℂ) * (Nat.card (H₀ ⧸ (H₀ ⊓ H_g).subgroupOf H₀) : ℂ) *
              (Nat.card ((L ⊓ U q.out : Subgroup T_loc) ⧸ Z.subgroupOf _) : ℂ) *
              ((Nat.card (U₁ ⧸ (U₁ ⊓ U q.out).subgroupOf U₁) : ℂ) *
               (Nat.card (U q.out ⧸ (U₁ ⊓ U q.out).subgroupOf (U q.out)) : ℂ)) := by ring
    field_simp [hn1, hn2, hn3]; linear_combination hmul

end Lib.HilbertGalois.SJL
