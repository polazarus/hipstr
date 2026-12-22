#![allow(
    clippy::too_many_lines,
    reason = "test idioms: one case per type and representation"
)]

use serde::Deserialize;
use serde_test::{
    Token, assert_de_tokens, assert_de_tokens_error, assert_ser_tokens, assert_tokens,
};

use super::borrow_deserialize;
use crate::HipBytes;

#[derive(Deserialize, Debug, PartialEq, Eq)]
struct MyStruct<'a> {
    #[serde(borrow, deserialize_with = "borrow_deserialize")]
    field: HipBytes<'a>,
}

#[test]
fn test_serde() {
    let empty = &HipBytes::new();
    assert_ser_tokens(empty, &[Token::Bytes(b"")]);
    assert_de_tokens(empty, &[Token::Bytes(b"")]);
    assert_de_tokens(empty, &[Token::ByteBuf(b"")]);
    assert_de_tokens(empty, &[Token::BorrowedBytes(b"")]);
    assert_de_tokens(empty, &[Token::Seq { len: Some(0) }, Token::SeqEnd]);
    assert_de_tokens(empty, &[Token::Str("")]);
    assert_de_tokens(empty, &[Token::String("")]);
    assert_de_tokens(empty, &[Token::BorrowedStr("")]);

    let small = &HipBytes::from(&[1, 2, 3]);
    assert_tokens(small, &[Token::Bytes(b"\x01\x02\x03")]);
    assert_de_tokens(small, &[Token::ByteBuf(b"\x01\x02\x03")]);
    assert_de_tokens(small, &[Token::BorrowedBytes(b"\x01\x02\x03")]);
    assert_de_tokens(
        small,
        &[
            Token::Seq { len: Some(3) },
            Token::U8(1),
            Token::U8(2),
            Token::U8(3),
            Token::SeqEnd,
        ],
    );
    assert_de_tokens(small, &[Token::Str("\x01\x02\x03")]);
    assert_de_tokens(small, &[Token::String("\x01\x02\x03")]);
    assert_de_tokens(small, &[Token::BorrowedStr("\x01\x02\x03")]);
}

#[test]
fn test_de_error() {
    assert_de_tokens_error::<HipBytes>(
        &[Token::Bool(true)],
        "invalid type: boolean `true`, expected a byte array",
    );
}

#[test]
fn test_serde_borrow() {
    use serde_json::Value;

    use super::super::HipBytes;
    use crate::Rc;

    let v = Value::from("abcdefghijklmnopqrstuvwxyz");
    let h1: HipBytes<'_, Rc> = borrow_deserialize(&v).unwrap();
    let h2: HipBytes<'_, Rc> = Deserialize::deserialize(&v).unwrap();
    assert!(h1.is_borrowed());
    assert!(!h2.is_borrowed());

    let s: MyStruct = serde_json::from_str(r#"{"field": "abcdefghijklmnopqrstuvwxyz"}"#).unwrap();
    assert!(s.field.is_borrowed());

    assert_de_tokens(
        &MyStruct {
            field: HipBytes::from(b"a"),
        },
        &[
            Token::Struct {
                name: "MyStruct",
                len: 1,
            },
            Token::Str("field"),
            Token::Bytes(b"a"),
            Token::StructEnd,
        ],
    );

    assert_de_tokens(
        &MyStruct {
            field: HipBytes::from(b"a"),
        },
        &[
            Token::Struct {
                name: "MyStruct",
                len: 1,
            },
            Token::Str("field"),
            Token::BorrowedBytes(b"a"),
            Token::StructEnd,
        ],
    );

    assert_de_tokens(
        &MyStruct {
            field: HipBytes::from(b"a"),
        },
        &[
            Token::Struct {
                name: "MyStruct",
                len: 1,
            },
            Token::Str("field"),
            Token::ByteBuf(b"a"),
            Token::StructEnd,
        ],
    );

    assert_de_tokens(
        &MyStruct {
            field: HipBytes::from(b"a"),
        },
        &[
            Token::Struct {
                name: "MyStruct",
                len: 1,
            },
            Token::Str("field"),
            Token::Seq { len: None },
            Token::U8(b'a'),
            Token::SeqEnd,
            Token::StructEnd,
        ],
    );

    assert_de_tokens(
        &MyStruct {
            field: HipBytes::from(b"a"),
        },
        &[
            Token::Struct {
                name: "MyStruct",
                len: 1,
            },
            Token::Str("field"),
            Token::Str("a"),
            Token::StructEnd,
        ],
    );

    assert_de_tokens(
        &MyStruct {
            field: HipBytes::from(b"a"),
        },
        &[
            Token::Struct {
                name: "MyStruct",
                len: 1,
            },
            Token::Str("field"),
            Token::String("a"),
            Token::StructEnd,
        ],
    );
    assert_de_tokens(
        &MyStruct {
            field: HipBytes::from(b"a"),
        },
        &[
            Token::Struct {
                name: "MyStruct",
                len: 1,
            },
            Token::Str("field"),
            Token::BorrowedStr("a"),
            Token::StructEnd,
        ],
    );
}

#[test]
fn test_serde_borrow_err() {
    assert_de_tokens_error::<MyStruct>(
        &[
            Token::Struct {
                name: "MyStruct",
                len: 1,
            },
            Token::Str("field"),
            Token::I32(0),
            Token::StructEnd,
        ],
        "invalid type: integer `0`, expected a byte array",
    );
}
