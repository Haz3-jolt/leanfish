example : "aé".toByteArray = b"a\xe9" := rfl

example : "é" = "e\u0301" := rfl

def wrongString : String := b"a"
