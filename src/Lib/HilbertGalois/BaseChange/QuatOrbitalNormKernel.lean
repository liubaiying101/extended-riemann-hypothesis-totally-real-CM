module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalCompositeOp
import Lib.ClassField.Global.AlbertBrauerHasseNoether
import Lib.ClassField.Global.ArtinMap
import Lib.ClassField.Global.NormTheorems
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalEtaFactor
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Global norm kernel, totally real Hasse norm, and local `η`-extraction

* `eta_ker_eq_principal_sup_adeleNorm`: `S.η.ker = Fˣ · N_{L/F}((𝔸_L^f)ˣ)` via
  `New.second_inequality`;
* `hasse_norm_totallyReal`: sign-free Hasse norm theorem for totally real cyclic prime-degree
  `L / F` via `TauCeti.GlobalNumberFields.signHom_surjective` and `New.hasse_norm`;
* `localOrbitalSum_eta_factor_and_localNorm`: extracts the canonical idele `z_γ` controlling
  the `S.η^i`-twist of `∏ᶠ u, O_{γ, u}(φ_{u, i})` and characterizes `a * z_γ ∈ N((𝔸_L^f)ˣ)` as
  local-norm + inert `2 p ∣ v_u(det)` matching for `a * γ`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section NormKernel

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

/-- **Sign-free Hasse norm theorem for totally real cyclic prime-degree `L / F`**: every `a ∈ Fˣ`
that is a finite adelic norm from `L` is a global norm from `Lˣ`. -/
theorem hasse_norm_totallyReal {p : ℕ} (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (a : Fˣ) (ha : New.principalIdele a ∈ (Units.map (New.adeleNorm F L)).range) :
    ∃ c : Lˣ, c.map (Algebra.norm F) = a := by
  classical
  have _ := hp
  have _ : IsCyclic (L ≃ₐ[F] L) := isCyclic_of_orderOf_eq_card σ (by
    rw [hσ_ord, IsGalois.card_aut_eq_finrank, hdeg])
  let chooseV : InfinitePlace F → InfinitePlace L := fun w =>
    Classical.choose (InfinitePlace.comap_surjective (K := L) w)
  have hchooseV : ∀ w, (chooseV w).comap (algebraMap F L) = w := fun w =>
    Classical.choose_spec (InfinitePlace.comap_surjective (K := L) w)
  let s : {v : InfinitePlace L // v.IsReal} → ℤˣ := fun v =>
    let w := v.1.comap (algebraMap F L)
    if v.1 = chooseV w then
      if 0 < InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w) (a : F) then 1 else -1
    else 1
  obtain ⟨b, hb⟩ := TauCeti.GlobalNumberFields.signHom_surjective (K := L) s
  have hnorm_ab : New.principalIdele (a * b.map (Algebra.norm F)) ∈
      (Units.map (New.adeleNorm F L)).range := by
    rw [map_mul]; exact mul_mem ha ⟨New.principalIdele b, New.map_adeleNorm_principalIdele b⟩
  have hpos : New.IsTotallyPositive (a * b.map (Algebra.norm F) : F) := by
    intro φ
    let w : InfinitePlace F := InfinitePlace.mk (Complex.ofRealHom.comp φ)
    let v₀ : InfinitePlace L := chooseV w
    have hv₀ : v₀.comap (algebraMap F L) = w := hchooseV w
    let ψ₀ : L →+* ℝ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v₀)
    have emb_mk {K : Type} [Field K] [NumberField K] [IsTotallyReal K] (f : K →+* ℝ) :
        InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal (InfinitePlace.mk (Complex.ofRealHom.comp f))) = f := by
      ext z; apply Complex.ofReal_injective; rw [InfinitePlace.embedding_of_isReal_apply]
      change (InfinitePlace.mk (Complex.ofRealHom.comp f)).embedding z = Complex.ofRealHom (f z)
      rw [InfinitePlace.embedding_mk_eq_of_isReal (by ext t; simp)]; rfl
    have hw_emb : InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w) = φ := emb_mk φ
    have hψ₀_comp : ψ₀.comp (algebraMap F L) = φ := by
      have hcomap := InfinitePlace.embedding_of_isReal_comap (algebraMap F L) (IsTotallyReal.isReal v₀)
      simpa [hv₀, hw_emb] using hcomap.symm
    let vOf : (L ≃ₐ[F] L) → InfinitePlace L := fun τ =>
      InfinitePlace.mk (Complex.ofRealHom.comp (ψ₀.comp τ.toRingHom))
    have hvOf_emb : ∀ τ, InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal (vOf τ)) =
        ψ₀.comp τ.toRingHom := fun τ => emb_mk (ψ₀.comp τ.toRingHom)
    have hvOf_comap : ∀ τ, (vOf τ).comap (algebraMap F L) = w := fun τ => by
      change (InfinitePlace.mk (Complex.ofRealHom.comp (ψ₀.comp τ.toRingHom))).comap (algebraMap F L) = w
      rw [InfinitePlace.comap_mk]; congr 1; ext y
      exact congrArg Complex.ofRealHom (by simpa [τ.commutes] using RingHom.congr_fun hψ₀_comp y)
    have hvOf_one : vOf 1 = v₀ := by
      have h_eq : Complex.ofRealHom.comp (ψ₀.comp (1 : L ≃ₐ[F] L).toRingHom) = v₀.embedding := by
        ext y; simp [ψ₀, InfinitePlace.embedding_of_isReal_apply]
      exact (congrArg InfinitePlace.mk h_eq).trans (InfinitePlace.mk_embedding v₀)
    have hvOf_inj : Function.Injective vOf := fun τ₁ τ₂ h => by
      ext z; apply ψ₀.injective
      simpa [hvOf_emb] using congrArg (fun u => InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal u) z) h
    have hrest_pos : 0 < ∏ τ ∈ Finset.univ.erase (1 : L ≃ₐ[F] L), ψ₀ (τ (b : L)) := by
      refine Finset.prod_pos fun τ hτ => ?_
      have hne : vOf τ ≠ v₀ := fun h => Finset.ne_of_mem_erase hτ (hvOf_inj (h.trans hvOf_one.symm))
      have hsig : TauCeti.GlobalNumberFields.signHom b ⟨vOf τ, IsTotallyReal.isReal _⟩ = 1 := by
        rw [hb]; exact ite_eq_right_iff.mpr fun h => absurd h (by simp [hvOf_comap τ, hne, v₀])
      simpa [hvOf_emb] using (TauCeti.GlobalNumberFields.signHom_apply_eq_one_iff b _).mp hsig
    have hprod_split : φ (Algebra.norm F (b : L)) =
        ψ₀ (b : L) * ∏ τ ∈ Finset.univ.erase (1 : L ≃ₐ[F] L), ψ₀ (τ (b : L)) := by
      rw [← hψ₀_comp, RingHom.comp_apply, Algebra.norm_eq_prod_automorphisms, map_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : L ≃ₐ[F] L))]; simp
    change 0 < φ ((a : F) * Algebra.norm F (b : L))
    rw [map_mul, hprod_split]
    by_cases ha_pos : 0 < φ (a : F)
    · have hb0 : 0 < ψ₀ (b : L) := (TauCeti.GlobalNumberFields.signHom_apply_eq_one_iff b
        ⟨v₀, IsTotallyReal.isReal v₀⟩).mp (by rw [hb]; simp [s, hchooseV w, hw_emb, ha_pos, v₀])
      exact mul_pos ha_pos (mul_pos hb0 hrest_pos)
    · have ha_neg : φ (a : F) < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ((map_ne_zero φ).mpr a.ne_zero)
      have hb0 : ψ₀ (b : L) < 0 := (TauCeti.GlobalNumberFields.signHom_apply_eq_neg_one_iff b
        ⟨v₀, IsTotallyReal.isReal v₀⟩).mp (by rw [hb]; simp [s, hchooseV w, hw_emb, ha_pos, v₀])
      exact mul_pos_of_neg_of_neg ha_neg (mul_neg_of_neg_of_pos hb0 hrest_pos)
  have hloc : ∀ u : New.FinPlace F, algebraMap F (New.LocField u) (a * b.map (Algebra.norm F) : F) ∈
      closure (Set.range fun y : L => algebraMap F (New.LocField u) (Algebra.norm F y)) := fun u => by
    obtain ⟨y, hy⟩ := hnorm_ab
    have hu : (New.adeleNorm F L y.val) u =
        algebraMap F (New.LocField u) (a * b.map (Algebra.norm F) : F) := congrArg (·.val u) hy
    rw [← hu]
    exact New.adeleNorm_mem_closure
  obtain ⟨c, hc⟩ := New.hasse_norm (K := F) (L := L) (a * b.map (Algebra.norm F)) hloc hpos
  exact ⟨c * b⁻¹, by rw [map_mul, map_inv, hc, mul_inv_cancel_right]⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
  {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
  {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ}

/-- **Class-field norm kernel**: `S.η.ker = Fˣ · N_{L/F}((𝔸_L^f)ˣ)`. -/
theorem eta_ker_eq_principal_sup_adeleNorm (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (hσ_ord : orderOf σ = p)
    (hw_v_q : w_v.q = v.q) (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (S : TwistedTraceSetup Q p σ w_v hw_v x) :
    S.η.ker = New.principalIdele.range ⊔ (Units.map (New.adeleNorm F L)).range := by
  have hcyc : IsCyclic (L ≃ₐ[F] L) := isCyclic_of_orderOf_eq_card σ (by
    rw [hσ_ord, IsGalois.card_aut_eq_finrank, hdeg])
  let W : Subgroup (New.𝔸f F)ˣ := New.principalIdele.range ⊔ (Units.map (New.adeleNorm F L)).range
  have hW_le : W ≤ S.η.ker := by
    refine sup_le (fun _ ⟨a, ha⟩ => ha ▸ S.η_principal a) ?_
    rintro _ ⟨y, rfl⟩
    change y ∈ S.η.ker.comap (Units.map (New.adeleNorm F L))
    refine New.mem_of_locIdele_mem (Subgroup.isClosed_of_isOpen _
      (S.η_open.preimage (New.continuous_adeleNorm F L).units_map)) fun w => ?_
    simp only [Subgroup.mem_comap, MonoidHom.mem_ker]; rw [New.adeleNorm_locIdele]
    exact (S.η_localNorm (w.below F) w rfl _).mpr ⟨_, rfl⟩
  have hη_ne_top : S.η.ker ≠ ⊤ := by
    intro htop
    let eL : L →ₐ[ℚ] New.Ω := IsAlgClosed.lift
    let _ : Algebra L New.Ω := eL.toRingHom.toAlgebra
    let _ : Algebra F New.Ω := (eL.toRingHom.comp (algebraMap F L)).toAlgebra
    have _ : IsScalarTower F L New.Ω := IsScalarTower.of_algebraMap_eq' rfl
    obtain ⟨χ, hχ⟩ := New.exists_isProGalois_ker_of_isCyclic (K := F) (L := L) hcyc
    have hcard : Nat.card ((New.QZChar.abelianLift χ).comp (New.artinAt Gal(New.Ω/F) v)).range ^ (p - 1) *
        p ^ {w : New.FinPlace L | w.below F = v}.ncard = p ^ p := by
      have h_mul : {w : New.FinPlace L | w.below F = v}.ncard *
          (New.QZChar.ker χ).relIndex (New.decompGroup Gal(New.Ω/F) (New.placeOver v)) = p :=
        (v.isPlaceOver_placeOver.ncard_above_mul_relIndex_eq_finrank (New.QZChar.ker χ)).trans hdeg
      rw [v.isPlaceOver_placeOver.range_abelianLift_comp_artinAt, ← Subgroup.relIndex_ker]
      rw [← h_mul] at hp
      rcases Nat.prime_mul_iff.mp hp with ⟨-, h_range_one⟩ | ⟨h_range_prime, h_one_place⟩
      · simp [← h_mul, h_range_one]
      · rw [← h_mul, h_one_place, one_mul, pow_one, ← pow_succ,
          Nat.sub_add_cancel h_range_prime.pos]
    have hset : {w : New.FinPlace L | w.below F = v} = {w_v} :=
      Set.ext fun w => ⟨fun hw => hw_v_uniq w hw, fun hw => hw ▸ hw_v⟩
    rw [hset, Set.ncard_singleton, pow_one] at hcard
    have htriv : ((New.QZChar.abelianLift χ).comp (New.artinAt Gal(New.Ω/F) v)).range = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨z, rfl⟩
      obtain ⟨z_w, hz_w⟩ : z ∈ (localNormAt hw_v).range := by
        rw [← S.η_localNorm v w_v hw_v, ← MonoidHom.mem_ker, htop]; trivial
      have hz_eq : (z : New.LocField v) = New.adeleNorm F L (New.locIdele w_v z_w).val v := by
        have hloc : New.locIdele v z = New.locIdele (w_v.below F) (New.localNorm F w_v z_w) := by
          rw [← hz_w]; cases hw_v; rfl
        simpa [hw_v] using congrArg (·.val v) (hloc.trans (New.adeleNorm_locIdele (K := F) (L := L) w_v z_w).symm)
      refine New.abelianLift_artinAt_eq_one_of_mem_closure ?_
      rw [hz_eq]; exact New.adeleNorm_mem_closure
    rw [htriv] at hcard
    simp only [Nat.card_eq_fintype_card, Fintype.card_ofSubsingleton, one_pow, one_mul] at hcard
    have hpow : p < p ^ p := Nat.lt_pow_self hp.one_lt; omega
  have hsub : S.η.range ≤ rootsOfUnity p ℂ := fun _ ⟨z, hz⟩ => hz ▸ S.η_pow z
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hfin_range : Finite S.η.range :=
    Finite.of_injective (Subgroup.inclusion hsub) (Subgroup.inclusion_injective hsub)
  have hcard_le : Nat.card S.η.range ≤ p :=
    (Nat.card_le_card_of_injective (Subgroup.inclusion hsub) (Subgroup.inclusion_injective hsub)).trans
      (card_rootsOfUnity ℂ p)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, S.η z₀ ≠ 1 := by
    by_contra h; push Not at h; exact hη_ne_top (eq_top_iff.mpr fun z _ => h z)
  have hp_dvd_card : p ∣ Nat.card S.η.range := by
    let g : S.η.range := ⟨S.η z₀, z₀, rfl⟩
    have hord : orderOf g = p := (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one
      (Subtype.ext (S.η_pow z₀)))).resolve_left fun h1 => hz₀ (congrArg Subtype.val (orderOf_eq_one_iff.mp h1))
    exact (congrArg (· ∣ Nat.card S.η.range) hord).mp (orderOf_dvd_natCard g)
  have hidx_eq : S.η.ker.index = p := by
    rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivRange S.η).toEquiv,
      Nat.le_antisymm hcard_le (Nat.le_of_dvd Nat.card_pos hp_dvd_card)]
  have _ : S.η.ker.FiniteIndex := ⟨by rw [hidx_eq]; exact hp.ne_zero⟩
  obtain ⟨_, hW_idx, _⟩ := New.second_inequality L (W := W)
    (Subgroup.isOpen_mono le_sup_right (New.isOpen_range_finite_idele_norm F L))
    (fun a _ => Subgroup.mem_sup_left ⟨a, rfl⟩) (fun y => Subgroup.mem_sup_right ⟨y, rfl⟩)
  rw [hdeg] at hW_idx
  by_contra hne
  have hlt := Subgroup.index_strictAnti (lt_of_le_of_ne hW_le (Ne.symm hne))
  omega

/-- **Local `η`-twist extraction and local-norm criterion**: for regular `γ ∈ Q.Dˣ` whose
`ω`-orbital sum is nonzero at every place, there is `z ∈ (𝔸_F^f)ˣ` such that
`∏ᶠ u, O_{γ, u}(φ_{u, i}) = (S.η z)⁻¹ ^ i * ∏ᶠ u, O_{γ, u}(φ_{u, 0})` and for every `a ∈ Fˣ`,
`principalIdele a * z ∈ N((𝔸_L^f)ˣ)` iff `a * γ` is a local twisted norm at every `σ`-fixed place
and satisfies `2 p ∣ v_u(det(a * γ))` at every inert unramified place. -/
theorem localOrbitalSum_eta_factor_and_localNorm (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (hσ_ord : orderOf σ = p)
    (hw_v_q : w_v.q = v.q) (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (hx : Valued.v x.val = WithZero.exp (-1))
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (q₀ : New.FinPlace F) (hq₀_S : q₀ ∉ Q.S)
    (hq₀_split : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = q₀ ∧ w₂.below F = q₀)
    (M : ℕ) (hM : S.r₀ ≤ M) (M_aux : New.FinPlace F → ℕ)
    (hM_aux : ∀ u ∈ S.Ram_aux, 1 ≤ M_aux u) (T : List (New.FinPlace F))
    (hT_split : ∀ u ∈ T, u ∉ Q.S ∧ u ≠ q₀ ∧
      ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (γ : Q.D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val)
    (hO_ne : ∀ u : New.FinPlace F, ∃ i : Fin p,
      let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
      localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
        (localDoubleCosetTestFn ((Q.ω * S.η ^ i.1).comp (New.locIdele u)) (S.K'_F_loc u)
          (heckeLocalMatF S q₀ M M_aux T g_T u)) γ_u ≠ 0) :
    ∃ z : (New.𝔸f F)ˣ,
      (∀ i : Fin p,
        (∏ᶠ u : New.FinPlace F,
          let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
          localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
            (localDoubleCosetTestFn ((Q.ω * S.η ^ i.1).comp (New.locIdele u)) (S.K'_F_loc u)
              (heckeLocalMatF S q₀ M M_aux T g_T u)) γ_u) =
        ((S.η z : ℂˣ) : ℂ)⁻¹ ^ i.1 *
          ∏ᶠ u : New.FinPlace F,
            let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
            localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
              (localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
                (heckeLocalMatF S q₀ M M_aux T g_T u)) γ_u) ∧
      ∀ a : Fˣ,
        let γ_a := Units.map (algebraMap F Q.D.Carrier).toMonoidHom a * γ
        (New.principalIdele a * z ∈ (Units.map (New.adeleNorm F L)).range ↔
          (∀ (u : New.FinPlace F) (w : New.FinPlace L) (hw : w.below F = u)
            (hw_fix : New.FinPlace.comap σ.toRingHom w = w),
            ∃ δ_w : GL (Fin 2) (New.LocField w),
              IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ_w
                (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ_a)))) ∧
          (∀ u : New.FinPlace F, u ∉ Q.S → u ∉ S.Ram_aux →
            (∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) →
            (2 * (p : ℤ)) ∣ (Valued.v
              (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ_a))).val.det).log)) :=
  localEtaFactor_main hp hdeg hσ_ord hw_v_q hw_v_uniq hx hS_split S q₀ hq₀_S hq₀_split M hM
    M_aux hM_aux T hT_split g_T γ hreg hO_ne

end NormKernel
end Lib.HilbertGalois.BaseChange
