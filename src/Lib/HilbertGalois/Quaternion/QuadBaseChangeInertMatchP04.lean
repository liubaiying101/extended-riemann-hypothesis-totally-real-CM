module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP02
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP03
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section Unfolding

lemma conj_orbital_summable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Z Z' K : Subgroup G) (g₀ : G) (hZ' : Z' = Z.map (MulAut.conj g₀⁻¹).toMonoidHom)
    (hZ_comm : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a)
    (val : G → ℂ)
    (hval : ∀ z ∈ Z, ∀ k ∈ K, ∀ g, val (z * g * k) = val g)
    (hS : Summable (fun q : DoubleCoset.Quotient (Z' : Set _) (K : Set _) ↦
      commensIndex (maxCompactSubgroup Z') (Z' ⊓ K.map (MulAut.conj q.out).toMonoidHom) *
      val (g₀ * q.out))) :
    Summable (fun q : DoubleCoset.Quotient (Z : Set _) (K : Set _) ↦
      commensIndex (maxCompactSubgroup Z) (Z ⊓ K.map (MulAut.conj q.out).toMonoidHom) *
      val q.out) := by
  obtain ⟨eQ, hterm⟩ := conj_orbital_equiv Z Z' K g₀ hZ' hZ_comm val hval
  rw [← eQ.summable_iff]
  exact hS.congr hterm

lemma summable_of_doubleCoset_finite {G : Type*} [Group G] [TopologicalSpace G]
    (Z Λ K : Subgroup G) (hΛZ : Λ ≤ Z) (f : G → ℂ)
    (hf_inv : ∀ a b : G, DoubleCoset.mk Z K a = DoubleCoset.mk Z K b → f a = f b)
    (hΛ_fin : {x : DoubleCoset.Quotient (Λ : Set _) (K : Set _) | f x.out ≠ 0}.Finite) :
    Summable (fun q : DoubleCoset.Quotient (Z : Set _) (K : Set _) ↦
      commensIndex (maxCompactSubgroup Z) (Z ⊓ K.map (MulAut.conj q.out).toMonoidHom) *
      f q.out) := by
  let p : DoubleCoset.Quotient (Λ : Set G) (K : Set G) →
      DoubleCoset.Quotient (Z : Set G) (K : Set G) :=
    Quotient.lift (s := DoubleCoset.setoid (Λ : Set G) (K : Set G))
      (fun x ↦ DoubleCoset.mk Z K x) fun a b hab ↦
        DoubleCoset.eq.mpr <|
          let ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.rel_iff.mp hab
          ⟨x, hΛZ hx, y, hy, hxy⟩
  have hfin : {q : DoubleCoset.Quotient (Z : Set _) (K : Set _) |
      commensIndex (maxCompactSubgroup Z) (Z ⊓ K.map (MulAut.conj q.out).toMonoidHom) *
      f q.out ≠ 0}.Finite := by
    refine (hΛ_fin.image p).subset fun q hq ↦ ?_
    rw [Set.mem_ofPred_eq] at hq
    have hne0 : f q.out ≠ 0 := right_ne_zero_of_mul hq
    let x := DoubleCoset.mk Λ K q.out
    have h_mk : DoubleCoset.mk Z K x.out = DoubleCoset.mk Z K q.out := by
      have hx_out : DoubleCoset.mk Λ K x.out = x := Quotient.out_eq x
      exact congrArg p hx_out
    have hx_out : f x.out ≠ 0 := by rwa [hf_inv x.out q.out h_mk]
    exact ⟨x, hx_out, Quotient.out_eq q⟩
  exact summable_of_ne_finset_zero (s := hfin.toFinset) fun q hq ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hq
    exact not_not.mp hq

lemma conj_O_eq {F : Type} [Field F] [NumberField F] (v : New.FinPlace F)
    (δ g₀ : GL (Fin 2) (New.LocField v))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠ 4 * (δ.det : New.LocField v))
    (φ : GL (Fin 2) (New.LocField v) → ℂ)
    (hφ : ∀ u ∈ New.localIntGL (Fin 2) v, ∀ k ∈ New.localIntGL (Fin 2) v,
      ∀ g, φ (u * g * k) = φ g) :
    let K_v := New.localIntGL (Fin 2) v
    let δ' := g₀⁻¹ * δ * g₀
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
    let Z_δ' : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ'}
    (∑' q : DoubleCoset.Quotient (Z_δ' : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ') (Z_δ' ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * δ' * q.out)) =
    (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * δ * q.out)) := by
  intro K_v δ' Z_δ Z_δ'
  have hZ_comm : ∀ a ∈ Z_δ, ∀ b ∈ Z_δ, a * b = b * a := fun a ha b hb ↦
    commute_of_commute_regular δ a b hreg ((Subgroup.mem_centralizer_iff.mp ha) δ rfl).symm
      ((Subgroup.mem_centralizer_iff.mp hb) δ rfl).symm
  have hZ_eq : Z_δ' = Z_δ.map (MulAut.conj g₀⁻¹).toMonoidHom := by
    ext x
    simp only [Z_δ', Z_δ, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
      Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · intro hx
      refine ⟨g₀ * x * g₀⁻¹, ?_, by group⟩
      calc δ * (g₀ * x * g₀⁻¹) = g₀ * (δ' * x) * g₀⁻¹ := by simp [δ']; group
        _ = g₀ * (x * δ') * g₀⁻¹ := by rw [hx]
        _ = (g₀ * x * g₀⁻¹) * δ := by simp [δ']; group
    · rintro ⟨y, hy, rfl⟩
      calc δ' * (g₀⁻¹ * y * g₀) = g₀⁻¹ * (δ * y) * g₀ := by simp [δ']; group
        _ = g₀⁻¹ * (y * δ) * g₀ := by rw [hy]
        _ = (g₀⁻¹ * y * g₀) * δ' := by simp [δ']; group
  have h := conj_orbital_eq Z_δ Z_δ' K_v g₀ hZ_eq hZ_comm (fun g ↦ φ (g⁻¹ * δ * g))
    fun z hz k hk g ↦ by
      have hzd : z⁻¹ * δ * z = δ := by
        have h1 := (Subgroup.mem_centralizer_iff.mp hz) δ rfl
        calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by rw [mul_assoc]
          _ = z⁻¹ * (z * δ) := by rw [h1]
          _ = δ := by group
      calc φ ((z * g * k)⁻¹ * δ * (z * g * k))
          = φ (k⁻¹ * (g⁻¹ * (z⁻¹ * δ * z) * g) * k) := by group
        _ = φ (g⁻¹ * δ * g) := by rw [hzd, hφ k⁻¹ (K_v.inv_mem hk) k hk]
  simpa only [show ∀ q : GL (Fin 2) (New.LocField v),
      (g₀ * q)⁻¹ * δ * (g₀ * q) = q⁻¹ * δ' * q from fun q ↦ by simp [δ']; group] using h

lemma conj_TO_eq (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (g₀ : GL (Fin 2) (New.LocField (w.below F)))
    (φ : GL (Fin 2) (New.LocField w) → ℂ)
    (hφ : ∀ u ∈ New.localIntGL (Fin 2) w, ∀ k ∈ New.localIntGL (Fin 2) w,
      ∀ g, φ (u * g * k) = φ g) :
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let ι_GL := Matrix.GeneralLinearGroup.map ι
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let γ' := (ι_GL g₀)⁻¹ * γ * ι_GL g₀
    let Z_γ : Subgroup (GL (Fin 2) (New.LocField w)) :=
      { carrier := {g | g * γ * (σ_loc g)⁻¹ = γ}, one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b) * γ * (σ_loc (a * b))⁻¹ = γ
          calc (a * b) * γ * (σ_loc (a * b))⁻¹ = a * (b * γ * (σ_loc b)⁻¹) * (σ_loc a)⁻¹ := by
                rw [map_mul, mul_inv_rev]; group
            _ = a * γ * (σ_loc a)⁻¹ := by rw [hb]
            _ = γ := ha
        inv_mem' := fun {a} ha ↦ by
          change a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = γ
          calc a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = a⁻¹ * (a * γ * (σ_loc a)⁻¹) * σ_loc a := by
                rw [map_inv, inv_inv, ha]
            _ = γ := by group }
    let Z_γ' : Subgroup (GL (Fin 2) (New.LocField w)) :=
      { carrier := {g | g * γ' * (σ_loc g)⁻¹ = γ'}, one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b) * γ' * (σ_loc (a * b))⁻¹ = γ'
          calc (a * b) * γ' * (σ_loc (a * b))⁻¹ = a * (b * γ' * (σ_loc b)⁻¹) * (σ_loc a)⁻¹ := by
                rw [map_mul, mul_inv_rev]; group
            _ = a * γ' * (σ_loc a)⁻¹ := by rw [hb]
            _ = γ' := ha
        inv_mem' := fun {a} ha ↦ by
          change a⁻¹ * γ' * (σ_loc a⁻¹)⁻¹ = γ'
          calc a⁻¹ * γ' * (σ_loc a⁻¹)⁻¹ = a⁻¹ * (a * γ' * (σ_loc a)⁻¹) * σ_loc a := by
                rw [map_inv, inv_inv, ha]
            _ = γ' := by group }
    (∑' q : DoubleCoset.Quotient (Z_γ' : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ') (Z_γ' ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * γ' * σ_loc q.out)) =
    (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * γ * σ_loc q.out)) := by
  intro ι ι_GL σ_loc K_w γ' Z_γ Z_γ'
  have hσ_incl : σ_loc (ι_GL g₀) = ι_GL g₀ := by
    apply Units.ext; exact Matrix.ext fun i j ↦ locSigma_comp_locIncl F hwσ (g₀ i j)
  have hZ_eq_map := Z_gamma_eq_map F hd h2 hσ hwσ γ δ hreg hnorm
  have hZ_comm : ∀ a ∈ Z_γ, ∀ b ∈ Z_γ, a * b = b * a := fun a ha b hb ↦ by
    dsimp only at hZ_eq_map
    have ha' : a ∈ Subgroup.map ι_GL (Subgroup.centralizer {δ}) := hZ_eq_map ▸ ha
    have hb' : b ∈ Subgroup.map ι_GL (Subgroup.centralizer {δ}) := hZ_eq_map ▸ hb
    obtain ⟨a', ha', rfl⟩ := ha'
    obtain ⟨b', hb', rfl⟩ := hb'
    rw [← map_mul, ← map_mul]
    congr 1
    exact commute_of_commute_regular δ a' b' hreg ((Subgroup.mem_centralizer_iff.mp ha') δ rfl).symm
      ((Subgroup.mem_centralizer_iff.mp hb') δ rfl).symm
  have hZ'_eq : Z_γ' = Z_γ.map (MulAut.conj (ι_GL g₀)⁻¹).toMonoidHom := by
    ext x
    simp only [Z_γ', Z_γ, Subgroup.mem_mk, Subgroup.mem_map,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · intro hx
      refine ⟨ι_GL g₀ * x * (ι_GL g₀)⁻¹, ?_, by group⟩
      change (ι_GL g₀ * x * (ι_GL g₀)⁻¹) * γ * (σ_loc (ι_GL g₀ * x * (ι_GL g₀)⁻¹))⁻¹ = γ
      rw [map_mul, map_mul, map_inv, hσ_incl]
      calc ι_GL g₀ * x * (ι_GL g₀)⁻¹ * γ * (ι_GL g₀ * σ_loc x * (ι_GL g₀)⁻¹)⁻¹
          = ι_GL g₀ * (x * γ' * (σ_loc x)⁻¹) * (ι_GL g₀)⁻¹ := by simp [γ']; group
        _ = γ := by rw [hx]; simp [γ']; group
    · rintro ⟨y, hy, rfl⟩
      change ((ι_GL g₀)⁻¹ * y * ι_GL g₀) * γ' * (σ_loc ((ι_GL g₀)⁻¹ * y * ι_GL g₀))⁻¹ = γ'
      rw [map_mul, map_mul, map_inv, hσ_incl]
      have hy' : y * γ * (σ_loc y)⁻¹ = γ := hy
      calc ((ι_GL g₀)⁻¹ * y * ι_GL g₀) * γ' * (ι_GL g₀⁻¹ * σ_loc y * ι_GL g₀)⁻¹
          = (ι_GL g₀)⁻¹ * (y * γ * (σ_loc y)⁻¹) * ι_GL g₀ := by simp [γ']; group
        _ = γ' := by rw [hy']
  have hσ_Kw : ∀ k ∈ K_w, σ_loc k ∈ K_w := fun k hk ↦ by
    rw [New.mem_intGL] at hk ⊢
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · change Valued.v (New.locMap _ hwσ (k i j)) ≤ 1
      rw [v_locSigma F hwσ]; exact hk.1 i j
    · rw [← map_inv]
      change Valued.v (New.locMap _ hwσ (k⁻¹ i j)) ≤ 1
      rw [v_locSigma F hwσ]; exact hk.2 i j
  have h := conj_orbital_eq Z_γ Z_γ' K_w (ι_GL g₀) hZ'_eq hZ_comm (fun g ↦ φ (g⁻¹ * γ * σ_loc g))
    fun z hz k hk g ↦ by
      have hz' : z⁻¹ * γ * σ_loc z = γ := by
        have h1 : z * γ * (σ_loc z)⁻¹ = γ := hz
        calc z⁻¹ * γ * σ_loc z = z⁻¹ * (z * γ * (σ_loc z)⁻¹) * σ_loc z := by rw [h1]
          _ = γ := by group
      calc φ ((z * g * k)⁻¹ * γ * σ_loc (z * g * k))
          = φ (k⁻¹ * (g⁻¹ * (z⁻¹ * γ * σ_loc z) * σ_loc g) * σ_loc k) := by
            rw [map_mul, map_mul]; group
        _ = φ (g⁻¹ * γ * σ_loc g) := by
            rw [hz', hφ k⁻¹ (K_w.inv_mem hk) (σ_loc k) (hσ_Kw k hk)]
  simpa only [show ∀ q : GL (Fin 2) (New.LocField w),
      (ι_GL g₀ * q)⁻¹ * γ * σ_loc (ι_GL g₀ * q) = q⁻¹ * γ' * σ_loc q from fun q ↦ by
    rw [map_mul, hσ_incl]; simp [γ']; group] using h

lemma conj_O_summable {F : Type} [Field F] [NumberField F] (v : New.FinPlace F)
    (δ g₀ : GL (Fin 2) (New.LocField v))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠ 4 * (δ.det : New.LocField v))
    (φ : GL (Fin 2) (New.LocField v) → ℂ)
    (hφ : ∀ u ∈ New.localIntGL (Fin 2) v, ∀ k ∈ New.localIntGL (Fin 2) v,
      ∀ g, φ (u * g * k) = φ g)
    (hS : Summable (fun q : DoubleCoset.Quotient
        (Subgroup.centralizer {g₀⁻¹ * δ * g₀} : Set _) (New.localIntGL (Fin 2) v : Set _) ↦
      commensIndex (maxCompactSubgroup (Subgroup.centralizer {g₀⁻¹ * δ * g₀}))
        (Subgroup.centralizer {g₀⁻¹ * δ * g₀} ⊓
          (New.localIntGL (Fin 2) v).map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * (g₀⁻¹ * δ * g₀) * q.out))) :
    Summable (fun q : DoubleCoset.Quotient
        (Subgroup.centralizer {δ} : Set _) (New.localIntGL (Fin 2) v : Set _) ↦
      commensIndex (maxCompactSubgroup (Subgroup.centralizer {δ}))
        (Subgroup.centralizer {δ} ⊓
          (New.localIntGL (Fin 2) v).map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * δ * q.out)) := by
  let K_v := New.localIntGL (Fin 2) v
  let δ' := g₀⁻¹ * δ * g₀
  let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
  let Z_δ' : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ'}
  have hZ_comm : ∀ a ∈ Z_δ, ∀ b ∈ Z_δ, a * b = b * a := fun a ha b hb ↦
    commute_of_commute_regular δ a b hreg ((Subgroup.mem_centralizer_iff.mp ha) δ rfl).symm
      ((Subgroup.mem_centralizer_iff.mp hb) δ rfl).symm
  have hZ_eq : Z_δ' = Z_δ.map (MulAut.conj g₀⁻¹).toMonoidHom := by
    ext x
    simp only [Z_δ', Z_δ, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
      Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · intro hx
      refine ⟨g₀ * x * g₀⁻¹, ?_, by group⟩
      calc δ * (g₀ * x * g₀⁻¹) = g₀ * (δ' * x) * g₀⁻¹ := by simp [δ']; group
        _ = g₀ * (x * δ') * g₀⁻¹ := by rw [hx]
        _ = (g₀ * x * g₀⁻¹) * δ := by simp [δ']; group
    · rintro ⟨y, hy, rfl⟩
      calc δ' * (g₀⁻¹ * y * g₀) = g₀⁻¹ * (δ * y) * g₀ := by simp [δ']; group
        _ = g₀⁻¹ * (y * δ) * g₀ := by rw [hy]
        _ = (g₀⁻¹ * y * g₀) * δ' := by simp [δ']; group
  refine conj_orbital_summable Z_δ Z_δ' K_v g₀ hZ_eq hZ_comm (fun g ↦ φ (g⁻¹ * δ * g))
    (fun z hz k hk g ↦ ?_) ?_
  · have hzd : z⁻¹ * δ * z = δ := by
      have h1 := (Subgroup.mem_centralizer_iff.mp hz) δ rfl
      calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by rw [mul_assoc]
        _ = z⁻¹ * (z * δ) := by rw [h1]
        _ = δ := by group
    calc φ ((z * g * k)⁻¹ * δ * (z * g * k))
        = φ (k⁻¹ * (g⁻¹ * (z⁻¹ * δ * z) * g) * k) := by group
      _ = φ (g⁻¹ * δ * g) := by rw [hzd, hφ k⁻¹ (K_v.inv_mem hk) k hk]
  · simpa only [show ∀ q : GL (Fin 2) (New.LocField v),
        (g₀ * q)⁻¹ * δ * (g₀ * q) = q⁻¹ * δ' * q from fun q ↦ by simp [δ']; group] using hS

lemma conj_TO_summable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (g₀ : GL (Fin 2) (New.LocField (w.below F)))
    (φ : GL (Fin 2) (New.LocField w) → ℂ)
    (hφ : ∀ u ∈ New.localIntGL (Fin 2) w, ∀ k ∈ New.localIntGL (Fin 2) w,
      ∀ g, φ (u * g * k) = φ g)
    (hS : let ι_GL : GL (Fin 2) (New.LocField (w.below F)) →* GL (Fin 2) (New.LocField w) :=
        Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl)
      let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
        Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
      let K_w := New.localIntGL (Fin 2) w
      let γ' := (ι_GL g₀)⁻¹ * γ * ι_GL g₀
      let Z_γ' := twistedCent σ_loc γ'
      Summable (fun q : DoubleCoset.Quotient (Z_γ' : Set _) (K_w : Set _) ↦
        commensIndex (maxCompactSubgroup Z_γ') (Z_γ' ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        φ (q.out⁻¹ * γ' * σ_loc q.out))) :
    let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let Z_γ := twistedCent σ_loc γ
    Summable (fun q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _) ↦
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * γ * σ_loc q.out)) := by
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  let ι_GL : GL (Fin 2) (New.LocField (w.below F)) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
  let K_w := New.localIntGL (Fin 2) w
  let γ' := (ι_GL g₀)⁻¹ * γ * ι_GL g₀
  let Z_γ := twistedCent σ_loc γ
  let Z_γ' := twistedCent σ_loc γ'
  have hσ_incl : σ_loc (ι_GL g₀) = ι_GL g₀ := by
    apply Units.ext; exact Matrix.ext fun i j ↦ locSigma_comp_locIncl F hwσ (g₀ i j)
  have hZ_eq_map := Z_gamma_eq_map F hd h2 hσ hwσ γ δ hreg hnorm
  have hZ_comm : ∀ a ∈ Z_γ, ∀ b ∈ Z_γ, a * b = b * a := fun a ha b hb ↦ by
    dsimp only at hZ_eq_map
    have ha' : a ∈ Subgroup.map ι_GL (Subgroup.centralizer {δ}) := hZ_eq_map ▸ ha
    have hb' : b ∈ Subgroup.map ι_GL (Subgroup.centralizer {δ}) := hZ_eq_map ▸ hb
    obtain ⟨a', ha', rfl⟩ := ha'
    obtain ⟨b', hb', rfl⟩ := hb'
    rw [← map_mul, ← map_mul]; congr 1
    exact commute_of_commute_regular δ a' b' hreg ((Subgroup.mem_centralizer_iff.mp ha') δ rfl).symm
      ((Subgroup.mem_centralizer_iff.mp hb') δ rfl).symm
  have hZ'_eq : Z_γ' = Z_γ.map (MulAut.conj (ι_GL g₀)⁻¹).toMonoidHom := by
    ext x
    simp only [Z_γ', Z_γ, twistedCent, Subgroup.mem_mk, Subgroup.mem_map,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · intro hx
      refine ⟨ι_GL g₀ * x * (ι_GL g₀)⁻¹, ?_, by group⟩
      change (ι_GL g₀ * x * (ι_GL g₀)⁻¹) * γ * (σ_loc (ι_GL g₀ * x * (ι_GL g₀)⁻¹))⁻¹ = γ
      rw [map_mul, map_mul, map_inv, hσ_incl]
      calc ι_GL g₀ * x * (ι_GL g₀)⁻¹ * γ * (ι_GL g₀ * σ_loc x * (ι_GL g₀)⁻¹)⁻¹
          = ι_GL g₀ * (x * γ' * (σ_loc x)⁻¹) * (ι_GL g₀)⁻¹ := by simp [γ']; group
        _ = γ := by rw [hx]; simp [γ']; group
    · rintro ⟨y, hy, rfl⟩
      change ((ι_GL g₀)⁻¹ * y * ι_GL g₀) * γ' * (σ_loc ((ι_GL g₀)⁻¹ * y * ι_GL g₀))⁻¹ = γ'
      rw [map_mul, map_mul, map_inv, hσ_incl]
      have hy' : y * γ * (σ_loc y)⁻¹ = γ := hy
      calc ((ι_GL g₀)⁻¹ * y * ι_GL g₀) * γ' * (ι_GL g₀⁻¹ * σ_loc y * ι_GL g₀)⁻¹
          = (ι_GL g₀)⁻¹ * (y * γ * (σ_loc y)⁻¹) * ι_GL g₀ := by simp [γ']; group
        _ = γ' := by rw [hy']
  have hσ_Kw : ∀ k ∈ K_w, σ_loc k ∈ K_w := fun k hk ↦ by
    rw [New.mem_intGL] at hk ⊢
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · change Valued.v (New.locMap _ hwσ (k i j)) ≤ 1
      rw [v_locSigma F hwσ]; exact hk.1 i j
    · rw [← map_inv]
      change Valued.v (New.locMap _ hwσ (k⁻¹ i j)) ≤ 1
      rw [v_locSigma F hwσ]; exact hk.2 i j
  refine conj_orbital_summable Z_γ Z_γ' K_w (ι_GL g₀) hZ'_eq hZ_comm (fun g ↦ φ (g⁻¹ * γ * σ_loc g))
    (fun z hz k hk g ↦ ?_) ?_
  · have hz' : z⁻¹ * γ * σ_loc z = γ := by
      have h1 : z * γ * (σ_loc z)⁻¹ = γ := hz
      calc z⁻¹ * γ * σ_loc z = z⁻¹ * (z * γ * (σ_loc z)⁻¹) * σ_loc z := by rw [h1]
        _ = γ := by group
    calc φ ((z * g * k)⁻¹ * γ * σ_loc (z * g * k))
        = φ (k⁻¹ * (g⁻¹ * (z⁻¹ * γ * σ_loc z) * σ_loc g) * σ_loc k) := by
          rw [map_mul, map_mul]; group
      _ = φ (g⁻¹ * γ * σ_loc g) := by
          rw [hz', hφ k⁻¹ (K_w.inv_mem hk) (σ_loc k) (hσ_Kw k hk)]
  · simpa only [show ∀ q : GL (Fin 2) (New.LocField w),
        (ι_GL g₀ * q)⁻¹ * γ * σ_loc (ι_GL g₀ * q) = q⁻¹ * γ' * σ_loc q from fun q ↦ by
      rw [map_mul, hσ_incl]; simp [γ']; group] using hS

end Unfolding

section HeckeAlgebraReduction

lemma v_lt_one_iff_le_exp_neg_one {γ : WithZero (Multiplicative ℤ)} :
    γ < 1 ↔ γ ≤ WithZero.exp (-1) := by
  rcases eq_or_ne γ 0 with rfl | hne
  · simp
  · obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hne
    have hγ : γ = WithZero.exp (Multiplicative.toAdd a) := ha.symm
    rw [hγ, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_le_exp]
    omega

end HeckeAlgebraReduction

end Lib.HilbertGalois.QBCI
