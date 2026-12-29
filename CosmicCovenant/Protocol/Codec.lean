import CosmicCovenant.Abstract.Digits

/-!
# Bytes as four base-4 digits

Words of `K` digits in base `R` are `Abstract.Digits`. A byte is such a word with `R = 4` and `K = 4`,
two bits to a digit, and a `ByteArray` is a list of them. Encoding and decoding undo each other, both
ways, for bytes and for whole arrays. The code only changes the notation: it neither compresses nor
finds or corrects errors.
-/

namespace CosmicCovenant.Codec

abbrev RadixWord (R K : Nat) := Abstract.Digits R K

abbrev encodeNat (R : Nat) [NeZero R] (K : Nat) (n : Nat) : RadixWord R K :=
  Abstract.digitsOf R K n

abbrev decodeNat (R : Nat) {K : Nat} (w : RadixWord R K) : Nat :=
  Abstract.valueOf R w

theorem decodeNat_lt (R : Nat) [NeZero R] {K : Nat} (w : RadixWord R K) :
    decodeNat R w < R ^ K :=
  Abstract.valueOf_lt R w

theorem decodeNat_encodeNat (R : Nat) [NeZero R] (K n : Nat) :
    decodeNat R (encodeNat R K n) = n % R ^ K :=
  Abstract.valueOf_digitsOf R K n

theorem encodeNat_decodeNat (R : Nat) [NeZero R] {K : Nat} (w : RadixWord R K) :
    encodeNat R K (decodeNat R w) = w :=
  Abstract.digitsOf_valueOf R w

abbrev QuatByte := RadixWord 4 4

def encodeByteQuat (b : UInt8) : QuatByte :=
  encodeNat 4 4 b.toNat

def decodeByteQuat (q : QuatByte) : UInt8 :=
  UInt8.ofNat (decodeNat 4 q)

theorem uint8_ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b := by
  rcases b with ⟨bv⟩
  show (⟨BitVec.ofNat 8 bv.toNat⟩ : UInt8) = ⟨bv⟩
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt bv.isLt

theorem byte_quat_roundtrip (b : UInt8) : decodeByteQuat (encodeByteQuat b) = b := by
  unfold decodeByteQuat encodeByteQuat
  have hv : b.toNat < 4 ^ 4 := b.toBitVec.isLt
  rw [decodeNat_encodeNat 4 4 b.toNat, Nat.mod_eq_of_lt hv]
  exact uint8_ofNat_toNat b

theorem quat_byte_roundtrip (q : QuatByte) : encodeByteQuat (decodeByteQuat q) = q := by
  unfold encodeByteQuat decodeByteQuat
  have hMod : (UInt8.ofNat (decodeNat 4 q)).toNat = decodeNat 4 q :=
    Nat.mod_eq_of_lt (decodeNat_lt 4 q)
  rw [hMod]
  exact encodeNat_decodeNat 4 q

def encodeBytesQuat (bytes : ByteArray) : List QuatByte :=
  bytes.data.toList.map encodeByteQuat

def decodeBytesQuat (qs : List QuatByte) : ByteArray :=
  ByteArray.mk ⟨qs.map decodeByteQuat⟩

theorem map_decode_encode (l : List UInt8) :
    (l.map encodeByteQuat).map decodeByteQuat = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, byte_quat_roundtrip, ih]

theorem map_encode_decode (l : List QuatByte) :
    (l.map decodeByteQuat).map encodeByteQuat = l := by
  induction l with
  | nil => rfl
  | cons q qs ih => simp only [List.map_cons, quat_byte_roundtrip, ih]

theorem packet_roundtrip (bytes : ByteArray) :
    decodeBytesQuat (encodeBytesQuat bytes) = bytes := by
  rcases bytes with ⟨⟨lst⟩⟩
  simp only [decodeBytesQuat, encodeBytesQuat, map_decode_encode]

theorem quat_packet_roundtrip (qs : List QuatByte) :
    encodeBytesQuat (decodeBytesQuat qs) = qs := by
  simp only [decodeBytesQuat, encodeBytesQuat, map_encode_decode]

end CosmicCovenant.Codec
