module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section RamHeckeDecomp
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma commensIndex_map_aut {G : Type*} [Group G] (φ : MulAut G) (A B : Subgroup G) :
    commensIndex (A.map φ.toMonoidHom) (B.map φ.toMonoidHom) = commensIndex A B := by
  have hinf : A.map φ.toMonoidHom ⊓ B.map φ.toMonoidHom = (A ⊓ B).map φ.toMonoidHom := by
    ext x
    refine ⟨fun ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩ ↦
        ⟨a, ⟨ha, φ.injective (hae.trans hbe.symm) ▸ hb⟩, hae⟩,
      fun ⟨a, ⟨haA, haB⟩, hae⟩ ↦ ⟨⟨a, haA, hae⟩, ⟨a, haB, hae⟩⟩⟩
  have card_eq (X Y : Subgroup G) :
      Nat.card (X.map φ.toMonoidHom ⧸ (Y.map φ.toMonoidHom).subgroupOf (X.map φ.toMonoidHom)) =
        Nat.card (X ⧸ Y.subgroupOf X) := by
    let f : X →* X.map φ.toMonoidHom :=
      { toFun := fun x ↦ ⟨φ x.1, x.1, x.2, rfl⟩
        map_one' := Subtype.ext (map_one φ)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul φ _ _) }
    have hf : Function.Surjective f := fun ⟨_, x, hx, he⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext he⟩
    have hcomap : ((Y.map φ.toMonoidHom).subgroupOf (X.map φ.toMonoidHom)).comap f = Y.subgroupOf X := by
      ext ⟨x, hx⟩
      change φ x ∈ Y.map φ.toMonoidHom ↔ x ∈ Y
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ φ.injective hyx ▸ hy, fun hxY ↦ ⟨x, hxY, rfl⟩⟩
    rw [← hcomap]
    exact (Nat.card_congr (quotientComapEquiv f hf _)).symm
  simp only [commensIndex, hinf, card_eq]

lemma maxCompactSubgroup_map_conj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Z : Subgroup G) {z : G} (hz : z ∈ Z) :
    (maxCompactSubgroup Z).map (MulAut.conj z).toMonoidHom = maxCompactSubgroup Z := by
  have step (w : G) (hw : w ∈ Z) :
      (maxCompactSubgroup Z).map (MulAut.conj w).toMonoidHom ≤ maxCompactSubgroup Z := by
    rw [Subgroup.map_le_iff_le_comap]
    refine iSup₂_le fun U hUZ ↦ iSup_le fun hU ↦ ?_
    rw [← Subgroup.map_le_iff_le_comap]
    have hUZ' : U.map (MulAut.conj w).toMonoidHom ≤ Z := by
      rintro _ ⟨u, hu, rfl⟩
      exact Z.mul_mem (Z.mul_mem hw (hUZ hu)) (Z.inv_mem hw)
    have hUc : IsCompact ((U.map (MulAut.conj w).toMonoidHom : Subgroup G) : Set G) := by
      change IsCompact ((fun u ↦ w * u * w⁻¹) '' (U : Set G))
      exact hU.image (by fun_prop)
    exact le_iSup_of_le (U.map (MulAut.conj w).toMonoidHom)
      (le_iSup_of_le hUZ' (le_iSup_of_le hUc le_rfl))
  refine le_antisymm (step z hz) ?_
  have hinv := Subgroup.map_mono (step z⁻¹ (Z.inv_mem hz)) (f := (MulAut.conj z).toMonoidHom)
  have hcancel : ((maxCompactSubgroup Z).map (MulAut.conj z⁻¹).toMonoidHom).map
      (MulAut.conj z).toMonoidHom = maxCompactSubgroup Z := by
    ext x
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rwa [show (MulAut.conj z).toMonoidHom ((MulAut.conj z⁻¹).toMonoidHom u) = u by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]; group]
    · intro hx
      refine ⟨z⁻¹ * x * z, ⟨x, hx, ?_⟩, ?_⟩
      · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
  rwa [hcancel] at hinv

lemma commensIndex_doubleCoset_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Z K : Subgroup G) {z u x : G} (hz : z ∈ Z) (hu : u ∈ K) :
    commensIndex (maxCompactSubgroup Z) (Z ⊓ K.map (MulAut.conj (z * x * u)).toMonoidHom) =
      commensIndex (maxCompactSubgroup Z) (Z ⊓ K.map (MulAut.conj x).toMonoidHom) := by
  have hK : K.map (MulAut.conj (z * x * u)).toMonoidHom =
      (K.map (MulAut.conj x).toMonoidHom).map (MulAut.conj z).toMonoidHom := by
    ext g
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨x * (u * k * u⁻¹) * x⁻¹, ⟨u * k * u⁻¹, K.mul_mem (K.mul_mem hu hk) (K.inv_mem hu), rfl⟩,
        by change z * (x * (u * k * u⁻¹) * x⁻¹) * z⁻¹ = (z * x * u) * k * (z * x * u)⁻¹; group⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨u⁻¹ * k * u, K.mul_mem (K.mul_mem (K.inv_mem hu) hk) hu,
        by change (z * x * u) * (u⁻¹ * k * u) * (z * x * u)⁻¹ = z * (x * k * x⁻¹) * z⁻¹; group⟩
  have hZ : Z.map (MulAut.conj z).toMonoidHom = Z := by
    ext g
    refine ⟨fun ⟨a, ha, he⟩ ↦ he ▸ Z.mul_mem (Z.mul_mem hz ha) (Z.inv_mem hz),
      fun hg ↦ ⟨z⁻¹ * g * z, Z.mul_mem (Z.mul_mem (Z.inv_mem hz) hg) hz, ?_⟩⟩
    change z * (z⁻¹ * g * z) * z⁻¹ = g; group
  have hinf : (Z ⊓ K.map (MulAut.conj x).toMonoidHom).map (MulAut.conj z).toMonoidHom =
      Z ⊓ K.map (MulAut.conj (z * x * u)).toMonoidHom := by
    ext g
    constructor
    · rintro ⟨a, ⟨haZ, haK⟩, rfl⟩
      refine ⟨hZ ▸ ⟨a, haZ, rfl⟩, hK ▸ ⟨a, haK, rfl⟩⟩
    · rintro ⟨hgZ, hgK⟩
      rw [← hZ] at hgZ; rw [hK] at hgK
      rcases hgZ with ⟨a, haZ, ha⟩
      rcases hgK with ⟨b, hbK, hb⟩
      exact ⟨a, ⟨haZ, ((MulAut.conj z).injective (ha.trans hb.symm)) ▸ hbK⟩, ha⟩
  conv_lhs => rw [← maxCompactSubgroup_map_conj Z hz, ← hinf]
  exact commensIndex_map_aut (MulAut.conj z) (maxCompactSubgroup Z)
    (Z ⊓ K.map (MulAut.conj x).toMonoidHom)

lemma commensIndex_mul_index_eq {G : Type*} [Group G] (A B C : Subgroup G)
    (hCB : C ≤ B) (hBA : B ≤ A) [Finite (B ⧸ C.subgroupOf B)] :
    commensIndex A B * (Nat.card (B ⧸ C.subgroupOf B) : ℂ) = commensIndex A C := by
  have h1 : ∀ (X : Subgroup G), Nat.card (X ⧸ (X.subgroupOf X)) = 1 := fun X ↦ by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨Quotient.ind₂ fun x y ↦ QuotientGroup.eq.mpr (x⁻¹ * y).2⟩,
      ⟨QuotientGroup.mk (1 : X)⟩⟩
  have hAB : A ⊓ B = B := inf_of_le_right hBA
  have hAC : A ⊓ C = C := inf_of_le_right (hCB.trans hBA)
  let f : B.subgroupOf A →* B :=
    { toFun := fun b ↦ ⟨b.1.1, b.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hf : Function.Surjective f := fun b ↦ ⟨⟨⟨b.1, hBA b.2⟩, b.2⟩, rfl⟩
  have hcomap : (C.subgroupOf B).comap f = (C.subgroupOf A).subgroupOf (B.subgroupOf A) := rfl
  let eBC : B.subgroupOf A ⧸ (C.subgroupOf A).subgroupOf (B.subgroupOf A) ≃ B ⧸ C.subgroupOf B :=
    hcomap ▸ quotientComapEquiv f hf (C.subgroupOf B)
  let eTot : (A ⧸ B.subgroupOf A) × (B ⧸ C.subgroupOf B) ≃ A ⧸ C.subgroupOf A :=
    (Equiv.prodCongr (Equiv.refl _) eBC.symm).trans
      (quotientTowerEquiv (C.subgroupOf A) (B.subgroupOf A) fun _ hx ↦ hCB hx)
  have hcard : Nat.card (A ⧸ B.subgroupOf A) * Nat.card (B ⧸ C.subgroupOf B) =
      Nat.card (A ⧸ C.subgroupOf A) := by
    rw [← Nat.card_prod, Nat.card_congr eTot]
  simp only [commensIndex, hAB, hAC, h1, Nat.cast_one, div_one]
  rw [← hcard, Nat.cast_mul]

lemma isClosed_centralizer_singleton {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (δ : G) :
    IsClosed (Subgroup.centralizer {δ} : Set G) := by
  have heq : (Subgroup.centralizer {δ} : Set G) = (fun g ↦ (g * δ, δ * g)) ⁻¹' Set.diagonal G := by
    ext g
    simp [Subgroup.mem_centralizer_iff, Set.mem_diagonal_iff, eq_comm]
  rw [heq]
  exact isClosed_diagonal.preimage (by fun_prop)

lemma localQuadChar_norm_det {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) :
    localQuadChar F d w hwσ δ.det = 1 := by
  let incl := New.locMap (w := w) (algebraMap F (quadExtField F d)) rfl
  let σ_w := New.locMap (w := w) (quadExtGalAut F d).toRingHom hwσ
  have hdet1 : (Matrix.GeneralLinearGroup.map incl δ).det = Units.map incl.toMonoidHom δ.det :=
    Units.ext (by simp [Matrix.GeneralLinearGroup.map, RingHom.map_det])
  have hdet2 : (Matrix.GeneralLinearGroup.map σ_w γ).det = Units.map σ_w.toMonoidHom γ.det :=
    Units.ext (by simp [Matrix.GeneralLinearGroup.map, RingHom.map_det])
  have hdet := congrArg Matrix.GeneralLinearGroup.det hnorm
  rw [map_mul] at hdet
  change (Matrix.GeneralLinearGroup.map incl δ).det =
    γ.det * (Matrix.GeneralLinearGroup.map σ_w γ).det at hdet
  rw [hdet1, hdet2] at hdet
  simp only [localQuadChar]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨γ.det, hdet⟩ h

noncomputable def doubleCosetIwahoriEquiv {G : Type*} [Group G] (Z K I : Subgroup G)
    (hIK : I ≤ K) :
    DoubleCoset.Quotient (Z : Set G) (I : Set G) ≃
      Σ q : DoubleCoset.Quotient (Z : Set G) (K : Set G),
        Quotient (MulAction.orbitRel
          ((Z.comap (MulAut.conj q.out).toMonoidHom).comap K.subtype)
          (K ⧸ I.subgroupOf K)) := by
  let S (q : DoubleCoset.Quotient (Z : Set G) (K : Set G)) : Subgroup K :=
    (Z.comap (MulAut.conj q.out).toMonoidHom).comap K.subtype
  let toRaw (g : G) :
      Σ q : DoubleCoset.Quotient (Z : Set G) (K : Set G),
        Quotient (MulAction.orbitRel (S q) (K ⧸ I.subgroupOf K)) :=
    let q := DoubleCoset.mk Z K g
    let h := DoubleCoset.mk_out_eq_mul Z K g
    let k : K := ⟨h.choose_spec.2.choose⁻¹, K.inv_mem h.choose_spec.2.choose_spec.1⟩
    ⟨q, Quotient.mk'' (QuotientGroup.mk k : K ⧸ I.subgroupOf K)⟩
  have toRaw_eq_of_decomp (g : G) (q₀ : DoubleCoset.Quotient (Z : Set G) (K : Set G))
      (z₀ : G) (hz₀ : z₀ ∈ Z) (k₀ : K) (hg : g = z₀ * q₀.out * k₀.1) :
      toRaw g = ⟨q₀, Quotient.mk'' (QuotientGroup.mk k₀ : K ⧸ I.subgroupOf K)⟩ := by
    have hq_eq : DoubleCoset.mk Z K g = q₀ := by
      rw [← DoubleCoset.out_eq' q₀, DoubleCoset.eq]
      exact ⟨z₀⁻¹, Z.inv_mem hz₀, k₀.1⁻¹, K.inv_mem k₀.2, by rw [hg]; group⟩
    have helper (q' : DoubleCoset.Quotient (Z : Set G) (K : Set G)) (hq' : q' = q₀)
        (z₁ k₁ : G) (hz₁ : z₁ ∈ Z) (hk₁ : k₁ ∈ K) (heq : q'.out = z₁ * g * k₁) :
        (⟨q', Quotient.mk'' (QuotientGroup.mk ⟨k₁⁻¹, K.inv_mem hk₁⟩ : K ⧸ I.subgroupOf K)⟩ :
          Σ r, Quotient (MulAction.orbitRel (S r) (K ⧸ I.subgroupOf K))) =
        ⟨q₀, Quotient.mk'' (QuotientGroup.mk k₀ : K ⧸ I.subgroupOf K)⟩ := by
      subst hq'
      refine Sigma.ext rfl (heq_of_eq (Quotient.sound ?_))
      rw [hg] at heq
      have hcalc : q'.out⁻¹ * (z₁ * z₀)⁻¹ * q'.out = k₀.1 * k₁ := by
        calc q'.out⁻¹ * (z₁ * z₀)⁻¹ * q'.out
            = q'.out⁻¹ * (z₁ * z₀)⁻¹ * (z₁ * (z₀ * q'.out * k₀.1) * k₁) := by rw [← heq]
          _ = k₀.1 * k₁ := by group
      have hs_K : q'.out⁻¹ * (z₁ * z₀)⁻¹ * q'.out ∈ K := by
        rw [hcalc]; exact K.mul_mem k₀.2 hk₁
      have hs_Z : q'.out * (q'.out⁻¹ * (z₁ * z₀)⁻¹ * q'.out) * q'.out⁻¹ ∈ Z := by
        rw [show q'.out * (q'.out⁻¹ * (z₁ * z₀)⁻¹ * q'.out) * q'.out⁻¹ = (z₁ * z₀)⁻¹ by group]
        exact Z.inv_mem (Z.mul_mem hz₁ hz₀)
      let s : S q' := ⟨⟨q'.out⁻¹ * (z₁ * z₀)⁻¹ * q'.out, hs_K⟩, hs_Z⟩
      have hact : s • (QuotientGroup.mk ⟨k₁⁻¹, K.inv_mem hk₁⟩ : K ⧸ I.subgroupOf K) =
          QuotientGroup.mk k₀ := by
        change QuotientGroup.mk (⟨_, hs_K⟩ * ⟨k₁⁻¹, K.inv_mem hk₁⟩) = QuotientGroup.mk k₀
        refine QuotientGroup.eq.mpr ?_
        change (⟨_, hs_K⟩ * ⟨k₁⁻¹, K.inv_mem hk₁⟩ : K).1⁻¹ * k₀.1 ∈ I
        simp only [Subgroup.coe_mul]
        have hid : (q'.out⁻¹ * (z₁ * z₀)⁻¹ * q'.out * k₁⁻¹)⁻¹ * k₀.1 = 1 := by
          rw [hcalc]; group
        rw [hid]; exact I.one_mem
      exact MulAction.mem_orbit_iff.mpr ⟨s⁻¹, by rw [← hact, inv_smul_smul]⟩
    exact helper (DoubleCoset.mk Z K g) hq_eq
      (DoubleCoset.mk_out_eq_mul Z K g).choose
      (DoubleCoset.mk_out_eq_mul Z K g).choose_spec.2.choose
      (DoubleCoset.mk_out_eq_mul Z K g).choose_spec.1
      (DoubleCoset.mk_out_eq_mul Z K g).choose_spec.2.choose_spec.1
      (DoubleCoset.mk_out_eq_mul Z K g).choose_spec.2.choose_spec.2
  have toRaw_congr (g₁ g₂ : G) (hrel : DoubleCoset.setoid (Z : Set G) (I : Set G) g₁ g₂) :
      toRaw g₁ = toRaw g₂ := by
    obtain ⟨z, hz, u, hu, rfl⟩ := DoubleCoset.rel_iff.mp hrel
    let q := DoubleCoset.mk Z K g₁
    obtain ⟨z₁, hz₁, k₁', hk₁', hh⟩ := DoubleCoset.mk_out_eq_mul Z K g₁
    have h₁_eq : g₁ = z₁⁻¹ * q.out * k₁'⁻¹ := by
      calc g₁ = z₁⁻¹ * (z₁ * g₁ * k₁') * k₁'⁻¹ := by group
        _ = z₁⁻¹ * q.out * k₁'⁻¹ := by rw [hh]
    let k₁ : K := ⟨k₁'⁻¹, K.inv_mem hk₁'⟩
    let ku : K := ⟨k₁.1 * u, K.mul_mem k₁.2 (hIK hu)⟩
    have h₂_eq : z * g₁ * u = (z * z₁⁻¹) * q.out * ku.1 := by
      calc z * g₁ * u = z * (z₁⁻¹ * q.out * k₁.1) * u := by rw [h₁_eq]
        _ = (z * z₁⁻¹) * q.out * ku.1 := by dsimp [ku]; group
    rw [toRaw_eq_of_decomp g₁ q z₁⁻¹ (Z.inv_mem hz₁) k₁ h₁_eq,
      toRaw_eq_of_decomp (z * g₁ * u) q (z * z₁⁻¹) (Z.mul_mem hz (Z.inv_mem hz₁)) ku h₂_eq]
    have hmk : (QuotientGroup.mk ku : K ⧸ I.subgroupOf K) = QuotientGroup.mk k₁ := by
      refine QuotientGroup.eq.mpr ?_
      change ku.1⁻¹ * k₁.1 ∈ I
      have hid : (k₁.1 * u)⁻¹ * k₁.1 = u⁻¹ := by group
      dsimp [ku]; rw [hid]; exact I.inv_mem hu
    rw [hmk]
  let invFiber (q : DoubleCoset.Quotient (Z : Set G) (K : Set G)) :
      Quotient (MulAction.orbitRel (S q) (K ⧸ I.subgroupOf K)) →
        DoubleCoset.Quotient (Z : Set G) (I : Set G) :=
    Quotient.lift (fun k : K ⧸ I.subgroupOf K ↦ DoubleCoset.mk Z I (q.out * k.out.1))
      fun (k₁ k₂ : K ⧸ I.subgroupOf K) h ↦ by
        obtain ⟨s, hs⟩ := h
        change s • k₂ = k₁ at hs
        have hku : (s.1.1 * k₂.out.1)⁻¹ * k₁.out.1 ∈ I := by
          have heq : (QuotientGroup.mk (s.1 * k₂.out) : K ⧸ I.subgroupOf K) =
              QuotientGroup.mk k₁.out :=
            (congrArg (s.1 • ·) (Quotient.out_eq' k₂) : s.1 • QuotientGroup.mk k₂.out = s • k₂).trans
              (hs.trans (Quotient.out_eq' k₁).symm)
          exact (QuotientGroup.eq.mp heq : (s.1 * k₂.out)⁻¹ * k₁.out ∈ I.subgroupOf K)
        refine DoubleCoset.eq.mpr ⟨(q.out * s.1.1 * q.out⁻¹)⁻¹, Z.inv_mem s.2,
          ((s.1.1 * k₂.out.1)⁻¹ * k₁.out.1)⁻¹, I.inv_mem hku, ?_⟩
        group
  refine
    { toFun := Quotient.lift (fun g ↦ toRaw g) toRaw_congr
      invFun := fun ⟨q, orb⟩ ↦ invFiber q orb
      left_inv := Quotient.ind fun g ↦ by
        let q := DoubleCoset.mk Z K g
        obtain ⟨z₁, hz₁, k₁', hk₁', hh⟩ := DoubleCoset.mk_out_eq_mul Z K g
        have h₁_eq : g = z₁⁻¹ * q.out * k₁'⁻¹ := by
          calc g = z₁⁻¹ * (z₁ * g * k₁') * k₁'⁻¹ := by group
            _ = z₁⁻¹ * q.out * k₁'⁻¹ := by rw [hh]
        let k₁ : K := ⟨k₁'⁻¹, K.inv_mem hk₁'⟩
        change invFiber (toRaw g).1 (toRaw g).2 = DoubleCoset.mk Z I g
        rw [toRaw_eq_of_decomp g q z₁⁻¹ (Z.inv_mem hz₁) k₁ h₁_eq]
        have hinv_k : invFiber q (Quotient.mk'' (QuotientGroup.mk k₁ : K ⧸ I.subgroupOf K)) =
            DoubleCoset.mk Z I (q.out * (QuotientGroup.mk k₁ : K ⧸ I.subgroupOf K).out.1) := rfl
        rw [hinv_k]
        have hkout : (QuotientGroup.mk k₁ : K ⧸ I.subgroupOf K).out.1⁻¹ * k₁.1 ∈ I :=
          (QuotientGroup.eq.mp (Quotient.out_eq' (QuotientGroup.mk k₁ : K ⧸ I.subgroupOf K)) :
            (QuotientGroup.mk k₁ : K ⧸ I.subgroupOf K).out⁻¹ * k₁ ∈ I.subgroupOf K)
        refine DoubleCoset.eq.mpr ⟨z₁⁻¹, Z.inv_mem hz₁,
          (QuotientGroup.mk k₁ : K ⧸ I.subgroupOf K).out.1⁻¹ * k₁.1, hkout, by
            rw [h₁_eq]; dsimp only [k₁]; group⟩
      right_inv := fun ⟨q, orb⟩ ↦ by
        induction orb using Quotient.ind with | _ k =>
          have hinv_k : invFiber q (Quotient.mk'' k) = DoubleCoset.mk Z I (q.out * k.out.1) := rfl
          change Quotient.lift (fun g ↦ toRaw g) toRaw_congr (invFiber q (Quotient.mk'' k)) =
            ⟨q, Quotient.mk'' k⟩
          rw [hinv_k]
          let p := DoubleCoset.mk Z I (q.out * k.out.1)
          have hp : p.out ∈ DoubleCoset.doubleCoset (q.out * k.out.1) Z I :=
            DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.mk_out_eq_mul Z I (q.out * k.out.1))
          rcases DoubleCoset.mem_doubleCoset.mp hp with ⟨z, hz, u, hu, hp_eq⟩
          have hmk_p : Quotient.lift (fun g ↦ toRaw g) toRaw_congr p = toRaw p.out := by
            conv_lhs => rw [← Quotient.out_eq' p]
            rfl
          change Quotient.lift (fun g ↦ toRaw g) toRaw_congr p = ⟨q, Quotient.mk'' k⟩
          rw [hmk_p]
          have hrel : DoubleCoset.setoid (Z : Set G) (I : Set G) p.out (q.out * k.out.1) :=
            DoubleCoset.rel_iff.mpr ⟨z⁻¹, Z.inv_mem hz, u⁻¹, I.inv_mem hu, by rw [hp_eq]; group⟩
          rw [toRaw_congr p.out (q.out * k.out.1) hrel,
            toRaw_eq_of_decomp (q.out * k.out.1) q 1 Z.one_mem k.out (by simp)]
          refine Sigma.ext rfl (heq_of_eq ?_)
          exact congrArg Quotient.mk'' (Quotient.out_eq' k) }

end RamHeckeDecomp

end Lib.HilbertGalois.QBCR
