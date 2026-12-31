def sampleText : String := "aé"

theorem sampleBytes : sampleText.toByteArray = b"a\xc3\xa9" := rfl

theorem escapedBytes : "\x00\n\"\\€😀".toByteArray =
    b"\x00\n\"\\\xe2\x82\xac\xf0\x9f\x98\x80" := rfl

theorem emptyBytes : "".toByteArray = b"" := rfl
